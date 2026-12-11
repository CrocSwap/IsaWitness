/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenance
public import IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenance
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

/-! An exact DC ZVA word is maintenance-free at the A64 decoder boundary. -/

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

local macro "prove_decode_maint" : tactic =>
  `(tactic| repeat' first
    | assumption
    | (ev_head run Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | (ev_head Eq.ndrec_symm; simp only [mt_ndrec_symm_const])
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | (ev_head ArmFull.writeReg; exact mt_writeReg _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact mt_writeReg _ _)
    | ev_unfold_head
    | exact mt_writeReg _ _
    | events_prims closure
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))


#prop_gen ArmFull.Functions.AArch64_CheckSystemAccess MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by prove_decode_maint
#prop_gen ArmFull.Functions.AArch64_BranchTargetException MaintFreeRun IsaWitness.Std.Leak.MaintenanceAuto by prove_decode_maint


theorem dcZva_execute_maint (x : Sys.Fields) (selected : Sys.DcZva x) :
    MaintFreeRun (Sys.execute x) := by
  obtain ⟨o1, cn, cm, o2⟩ := selected
  unfold Sys.execute
  rw [o1, cn, cm, o2]
  change MaintFreeRun (do
    let ps ← readReg Register.PSTATE
    DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL 1#2 3#3 7#4 1#3 4#4 x.rt.toNat)
  exact mt_bind _ _ (mt_readReg _) fun ps =>
    IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc ps.EL _ _ _ _ _ _

theorem dcZva_body_maint (x : Sys.Fields) (selected : Sys.DcZva x) :
    MaintFreeRun (Sys.body x) :=
  mt_bind _ _ (IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.AArch64_CheckSystemAccess _ _ _ _ _ _ _) fun _ =>
    dcZva_execute_maint x selected

private theorem dcZvaTail_maint (x : Sys.Fields) (selected : Sys.DcZva x) :
    MaintFreeRun (Sys.dcZvaBody.prog x).run := by
  have same : (Sys.dcZvaBody.prog x).run = Sys.body x := by
    funext s
    exact (Sys.selected_run x selected s).symm
  rw [same]
  exact dcZva_body_maint x selected

private theorem dcZvaBti_maint (x : Sys.Fields) (selected : Sys.DcZva x) (bti : Bool) :
    MaintFreeRun (EodCases.eodW bti (Sys.dcZvaBody.prog x)).run := by
  cases bti
  · exact dcZvaTail_maint x selected
  · unfold MaintFreeRun
    intro s
    have normal := (dcZvaTail_maint x selected).atState s
    change MaintFreeAt (Prog.test btiFault (EodCases.bteCall (Sys.dcZvaBody.prog x)) (Sys.dcZvaBody.prog x)).run s
    by_cases fault : btiFault s = true
    · have taken : MaintFreeAt (EodCases.bteCall (Sys.dcZvaBody.prog x)).run s := by
        refine MaintFreeAt.of_result_eq
          (reference := (AArch64_BranchTargetException (pcBits s) >>= fun _ => (Sys.dcZvaBody.prog x).run))
          rfl ?_
        exact MaintFreeAt.bind ((IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits s)).atState s)
          fun _ t _ => (dcZvaTail_maint x selected).atState t
      exact MaintFreeAt.of_result_eq (by simp [Prog.run_test, fault]) taken
    · exact MaintFreeAt.of_result_eq (by simp [Prog.run_test, fault]) normal

theorem dcZvaProgram_maint (x : Sys.Fields) (selected : Sys.DcZva x) (bti : Bool) :
    MaintFreeRun (Sys.program bti x).run := by
  unfold MaintFreeRun at *
  intro s
  simp only [Sys.program, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.bumps, List.foldr_nil]
  let start : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  exact (dcZvaBti_maint x selected bti).atState start

theorem exactDcZvaDecode_maint {real : Type} [SailReal real] {s : State} {pc : Int}
    (x : Sys.Fields) (selected : Sys.DcZva x) (ready : UserReady Sys.form s) :
    MaintFreeAt (__DecodeA64 (real := real) pc (Sys.encode x)) s := by
  exact MaintFreeAt.of_result_eq (Sys.step x selected real pc s ready)
    ((dcZvaProgram_maint x selected (featureAt s.regs .FEAT_BTI)).atState s)

def IsDcZvaWord (word : BitVec 32) : Prop := word &&& 0xffffffe0#32 = 0xd50b7420#32

theorem dcZva_fields_of_word (word : BitVec 32) (isZva : IsDcZvaWord word) :
    ∃ fields : Sys.Fields, Sys.DcZva fields ∧ Sys.encode fields = word := by
  refine ⟨⟨3#3, 7#4, 4#4, 1#3, word.extractLsb' 0 5⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 6817#13 +++ 3#3 +++ 7#4 +++ 4#4 +++ 1#3 +++ word.extractLsb' 0 5 = word
  unfold IsDcZvaWord at isZva
  apply BitVec.eq_of_getLsbD_eq
  intro bit below
  have exactBit := congrArg (fun w : BitVec 32 => w.getLsbD bit) isZva
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.zero_add]
  iterate 32
    rcases bit with _ | bit
    · simp (config := { decide := true }) at exactBit ⊢ <;>
        first | exact exactBit | exact exactBit.symm | rfl
  omega

theorem dcZvaWordDecode_maint {real : Type} [SailReal real] {s : State} {pc : Int} {word : BitVec 32}
    (isZva : IsDcZvaWord word) (ready : UserReady Sys.form s) :
    MaintFreeAt (__DecodeA64 (real := real) pc word) s := by
  obtain ⟨fields, selected, rfl⟩ := dcZva_fields_of_word word isZva
  exact exactDcZvaDecode_maint fields selected ready


end IsaWitness.Std.Leak
end
