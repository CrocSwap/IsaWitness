/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.SystemTrapProjection
public import IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import IsaWitness.Std.Cycle.Proof.S3SpAlign
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.Arch.Exception.Internal.UndefEntry
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem alignmentAbort_projection {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : ExecInvP W sX s) (va : BitVec 64) (acc : AccessDescriptor)
    (noLs64 : acc.ls64 = false) (data : (acc.acctype == .AccessType_IFETCH) = false) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      ((Exc.alignmentAbort va acc).run s) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 h.1).1).1
  obtain ⟨t, taken, ep, proj⟩ := alignmentAbort_taken_with_terminal acc va noLs64
    (abort_projection_terminal hw data s rfl)
  change (Exc.alignmentAbort va acc).run s = _ at taken
  rw [taken]
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP h)⟩⟩

theorem spAlignmentFault_projection {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : ExecInvP W sX s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (Exc.spAlignmentFault.run s) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 h.1).1).1
  obtain ⟨phase, ⟨sync, enc⟩, kernel, _, _, _⟩ := execW_iff.1 hw
  obtain ⟨t, taken, _, _, _, ep⟩ := spAlignmentFault_entry s phase sync kernel (thisInstrA64_iff.1 enc)
  rw [taken]
  have user := hw.1.1.user
  obtain ⟨_, _, ⟨rec, _, _, _, _, rfl⟩, same, route⟩ :=
    spAlignmentFault_handoff_with_record s user.el0 user.noAArch32Above.2.2
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have lvl : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    unfold el
    rw [undefTarget_eq]
    split <;> simp
  have on2 : el = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have avail : haveEL s.regs el = true := by
    unfold el
    rw [undefTarget_eq]
    split
    · rename_i he
      exact el2Enabled_haveEL s (Bool.and_eq_true_iff.mp he).1
    · rfl
  have proj := (faultingPC_projection phase sync same lvl avail on2 (route.symm.trans taken)).2.2.2.1
  exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
    by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP h)⟩⟩

end
end IsaWitness.Std.Cycle.Proof
