/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Program
public import IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.SimdControlFacts

public section
namespace IsaWitness.Std.SveAccess
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdControlFacts
set_option autoImplicit false

variable {P : Prog → Prop}
variable (closed : ControlClosed P)
variable (enter : ∀ kind code target, P (enterTrap kind code target))
include closed enter

theorem routeTrap_closed (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    P (routeTrap kind code target) := by
  unfold routeTrap
  split
  · apply SimdControlFacts.askEL2 closed
    intro enabled
    cases enabled
    · exact enter _ _ _
    · exact closed.test (enter _ _ _) (enter _ _ _)
  · exact enter _ _ _

theorem vectorTrap_closed (stream : Bool) (target : BitVec 2) : P (vectorTrap stream target) := by
  cases stream <;> exact routeTrap_closed closed enter _ _ _

variable (fp : ∀ target, P (fpTrap target)) (undef : P (.raise (fun _ => .Error_Undefined ())))
include fp undef

theorem vectorEL3_closed (stream : Bool) {next : Prog} (h : P next) : P (checkVectorEL3 stream next) := by
  unfold checkVectorEL3
  apply closed.test
  · cases stream
    · exact closed.test undef (vectorTrap_closed closed enter _ _)
    · exact vectorTrap_closed closed enter true EL3
  · cases stream
    · exact SimdControlFacts.checkEL3 closed h fp undef
    · exact closed.test (fp EL3) h

theorem vectorEL2_closed (stream : Bool) {next : Prog} (h : P next) : P (checkVectorEL2 stream next) := by
  have tail := vectorEL3_closed closed enter fp undef stream h
  unfold checkVectorEL2
  apply SimdControlFacts.askEL2 closed
  intro enabled
  cases enabled
  · exact tail
  · exact closed.test (vectorTrap_closed closed enter _ _)
      (closed.test (closed.test (fp EL2) tail) (closed.test (fp EL2) tail))

theorem vectorMode_closed (stream : Bool) {next : Prog} (h : P next) : P (checkVectorMode stream next) := by
  have tail := vectorEL2_closed closed enter fp undef stream h
  unfold checkVectorMode
  apply closed.bump
  apply SimdControlFacts.askHost closed
  intro host
  cases host
  · exact closed.test (vectorTrap_closed closed enter _ _) (closed.test (fp EL1) tail)
  · exact tail

theorem checkSVE_closed {next : Prog} (h : P next) : P (checkSVE next) := by
  unfold checkSVE
  exact closed.test (vectorMode_closed closed enter fp undef true h)
    (closed.test (vectorMode_closed closed enter fp undef true (routeTrap_closed closed enter _ _ _))
      (vectorMode_closed closed enter fp undef false h))

end IsaWitness.Std.SveAccess
end
