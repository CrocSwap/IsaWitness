/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.Regime

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

variable {ls : List Loc} (mem : ∀ l ∈ accessReads, l ∈ ls)
include mem

theorem enterTrap_reads (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    (enterTrap kind code target).Reads ls := by
  refine .choose (fun _ => .choose (fun _ => .choose (fun _ => .call ?_ (fun _ => .done))))
  intro s s' agrees
  rw [agree_PC agrees (mem _ (by decide : Loc.field ._PC ∈ accessReads))]

theorem routeTrap_reads (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    (routeTrap kind code target).Reads ls := by
  unfold routeTrap
  split
  · apply askEL2_reads mem
    intro enabled
    cases enabled
    · exact enterTrap_reads mem _ _ _
    · exact testRegs_reads (by simd_reads mem) (enterTrap_reads mem _ _ _) (enterTrap_reads mem _ _ _)
  · exact enterTrap_reads mem _ _ _

theorem vectorTrap_reads (stream : Bool) (target : BitVec 2) :
    (vectorTrap stream target).Reads ls := by
  cases stream <;> exact routeTrap_reads mem _ _ _

theorem el1Blocked_reads (stream : Bool) : ReadsRegs ls (VectorEnable.el1Blocked stream) := by
  intro r r' agrees
  have c : Register.CPACR_EL1.get r = Register.CPACR_EL1.get r' :=
    agree_b64 agrees .CPACR_EL1 (mem _ (by decide : Loc.bBitVec_64 .CPACR_EL1 ∈ accessReads))
  simp only [VectorEnable.el1Blocked, c]

theorem el2Blocked_reads (stream : Bool) : ReadsRegs ls (VectorEnable.el2Blocked stream) := by
  have uses : ReadsRegs ls el2TrapUsesFpen := by simd_reads mem
  intro r r' agrees
  have c : Register.CPTR_EL2.get r = Register.CPTR_EL2.get r' :=
    agree_b64 agrees .CPTR_EL2 (mem _ (by decide : Loc.bBitVec_64 .CPTR_EL2 ∈ accessReads))
  have hcr : Register.HCR_EL2.get r = Register.HCR_EL2.get r' :=
    agree_b64 agrees .HCR_EL2 (mem _ (by decide : Loc.bBitVec_64 .HCR_EL2 ∈ accessReads))
  simp only [VectorEnable.el2Blocked, uses _ _ agrees, c, hcr]

theorem el3Blocked_reads (stream : Bool) :
    ReadsRegs ls (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) := by
  have present : ReadsRegs ls hasEL3 := by simd_reads mem
  intro r r' agrees
  have c : Register.CPTR_EL3.get r = Register.CPTR_EL3.get r' :=
    agree_b64 agrees .CPTR_EL3 (mem _ (by decide : Loc.bBitVec_64 .CPTR_EL3 ∈ accessReads))
  simp only [VectorEnable.el3Blocked, present _ _ agrees, c]

theorem checkVectorEL3_reads (stream : Bool) {next : Prog} (h : next.Reads ls) :
    (checkVectorEL3 stream next).Reads ls := by
  unfold checkVectorEL3
  apply testRegs_reads (el3Blocked_reads mem stream)
  · cases stream
    · simp only [Bool.false_eq_true, ite_false]
      exact testRegs_reads (by simd_reads mem) (.raise (by intros; rfl)) (vectorTrap_reads mem _ _)
    · simpa only [ite_true] using vectorTrap_reads mem true EL3
  · cases stream
    · simp only [Bool.false_eq_true, ite_false, checkEL3]
      exact testRegs_reads (by simd_reads mem)
        (testRegs_reads (by simd_reads mem) (.raise (by intros; rfl)) (fpTrap_reads _)) h
    · simp only [ite_true]
      exact testRegs_reads (by simd_reads mem) (fpTrap_reads _) h

theorem checkVectorEL2_reads (stream : Bool) {next : Prog} (h : next.Reads ls) :
    (checkVectorEL2 stream next).Reads ls := by
  have tail := checkVectorEL3_reads mem stream h
  unfold checkVectorEL2
  apply askEL2_reads mem
  intro enabled
  cases enabled
  · exact tail
  · exact testRegs_reads (el2Blocked_reads mem stream) (vectorTrap_reads mem _ _)
      (testRegs_reads (by simd_reads mem)
        (testRegs_reads (by simd_reads mem) (fpTrap_reads _) tail)
        (testRegs_reads (by simd_reads mem) (fpTrap_reads _) tail))

theorem checkVectorMode_reads (stream : Bool) {next : Prog} (h : next.Reads ls) :
    (checkVectorMode stream next).Reads ls := by
  have tail := checkVectorEL2_reads mem stream h
  unfold checkVectorMode
  apply Prog.Reads.bump
  apply askHost_reads mem
  intro host
  cases host
  · exact testRegs_reads (el1Blocked_reads mem stream) (vectorTrap_reads mem _ _)
      (testRegs_reads (by simd_reads mem) (fpTrap_reads _) tail)
  · exact tail

theorem checkSVE_reads {next : Prog} (h : next.Reads ls) : (checkSVE next).Reads ls := by
  unfold checkSVE
  apply testRegs_reads (by simd_reads mem) (checkVectorMode_reads mem true h)
  exact testRegs_reads (by simd_reads mem)
    (checkVectorMode_reads mem true (routeTrap_reads mem _ _ _)) (checkVectorMode_reads mem false h)

end IsaWitness.Std.SveAccess
end
