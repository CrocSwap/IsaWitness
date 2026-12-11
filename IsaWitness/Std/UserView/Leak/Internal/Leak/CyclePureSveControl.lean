/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.Kit.SveAccess.Reads
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureVectorControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePureSpecialControl
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBtiPure
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SveAccess SveCount
open IsaWitness.Std.Forms.Sve.Cntd
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

private theorem enterSveTrap_public (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    PublicControlProg (enterTrap kind code target) := by
  unfold enterTrap
  refine ⟨?_, fun _ => ⟨?_, fun _ => chooseBits_public fun _ => PublicControlProg.call⟩⟩ <;>
    intro label a b v w same left right <;>
    cases a <;> cases b <;> cases same <;>
    change EStateM.Result.ok _ _ = EStateM.Result.ok v _ at left <;>
    change EStateM.Result.ok _ _ = EStateM.Result.ok w _ at right <;>
    exact (EStateM.Result.ok.inj left).1.symm.trans (EStateM.Result.ok.inj right).1

private theorem routeSveTrap_public (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    PublicControlProg (routeTrap kind code target) := by
  unfold routeTrap
  split
  · apply askEL2_public
    intro enabled
    cases enabled
    · exact enterSveTrap_public _ _ _
    · exact testAccess_public (by simd_reads fun _ h => h) (enterSveTrap_public _ _ _) (enterSveTrap_public _ _ _)
  · exact enterSveTrap_public _ _ _

private theorem vectorTrap_public (stream : Bool) (target : BitVec 2) :
    PublicControlProg (vectorTrap stream target) := by
  cases stream <;> exact routeSveTrap_public _ _ _

private theorem checkVectorEL3_public (stream : Bool) {next : Prog} (h : PublicControlProg next) :
    PublicControlProg (checkVectorEL3 stream next) := by
  unfold checkVectorEL3
  apply testAccess_public (el3Blocked_reads (fun _ h => h) stream)
  · cases stream
    · simp only [Bool.false_eq_true, ite_false]
      exact testAccess_public (by simd_reads fun _ h => h) PublicControlProg.raise (vectorTrap_public _ _)
    · exact vectorTrap_public true EL3
  · cases stream
    · unfold checkEL3
      exact testAccess_public (condition := fun r => hasEL3 r && el3TrapEnabled r)
        (by simd_reads fun _ h => h)
        (testAccess_public (condition := el3TrapUndefined) (by simd_reads fun _ h => h)
          PublicControlProg.raise PublicControlProg.call) h
    · exact testAccess_public (condition := fun r => hasEL3 r && el3TrapEnabled r)
        (by simd_reads fun _ h => h) PublicControlProg.call h


private theorem checkVectorEL2_public (stream : Bool) {next : Prog} (h : PublicControlProg next) :
    PublicControlProg (checkVectorEL2 stream next) := by
  have tail := checkVectorEL3_public stream h
  unfold checkVectorEL2
  apply askEL2_public
  intro enabled
  cases enabled
  · exact tail
  · exact testAccess_public (el2Blocked_reads (fun _ h => h) stream) (vectorTrap_public _ _)
      (testAccess_public (by simd_reads fun _ h => h)
        (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call tail)
        (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call tail))

private theorem checkVectorMode_public (stream : Bool) {next : Prog} (h : PublicControlProg next) :
    PublicControlProg (checkVectorMode stream next) := by
  have tail := checkVectorEL2_public stream h
  unfold checkVectorMode
  apply PublicControlProg.bump
  apply askHost_public
  intro host
  cases host
  · exact testAccess_public (el1Blocked_reads (fun _ h => h) stream) (vectorTrap_public _ _)
      (testAccess_public (by simd_reads fun _ h => h) PublicControlProg.call tail)
  · exact tail

private theorem checkSVE_public {next : Prog} (h : PublicControlProg next) : PublicControlProg (checkSVE next) := by
  unfold checkSVE
  exact testAccess_public (by simd_reads fun _ h => h) (checkVectorMode_public true h)
    (testAccess_public (by simd_reads fun _ h => h)
      (checkVectorMode_public true (routeSveTrap_public _ _ _)) (checkVectorMode_public false h))

private theorem cntd_body_public (bti : Bool) (x : Fields) : PublicControlProg (body bti x) := by
  have finishPub : PublicControlProg (finish x.imm4 x.pattern x.rd) := by
    unfold finish
    exact testAccess_public (by simd_reads fun _ h => h)
      (lengthSetup_public true (gprResult_prog_publicControlProg _ _ _))
      (lengthSetup_public false (gprResult_prog_publicControlProg _ _ _))
  unfold body available
  exact testAccess_public (by simd_reads fun _ h => h)
    (eodW_publicControlProg _ _ (checkSVE_public finishPub))
    (eodW_publicControlProg _ _ PublicControlProg.raise)

theorem cntd_cases_public :
    ∀ c ∈ spec.cases, ∀ (real : Type) [SailReal real] (x : spec.Fields), PublicControlProg (c.prog real x) := by
  intro c hc real _ x
  change c ∈ EodCases.cases body form.seeIndex [] at hc
  rcases List.mem_cons.1 hc with rfl | tail
  · exact decodePrefix_publicControlProg _ _ _ (cntd_body_public false x)
  · obtain rfl := List.mem_singleton.mp tail
    exact decodePrefix_publicControlProg _ _ _ (cntd_body_public true x)

end IsaWitness.Std.Leak
end
