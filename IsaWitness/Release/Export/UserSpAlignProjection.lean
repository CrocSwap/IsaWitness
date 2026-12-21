/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3CallSub.Exc
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Undef
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Export.UserSpAlign
public import IsaWitness.Release.Export.UserReadAlignProjection

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Cycle.Proof.User.Syndrome
namespace IsaWitness.Release.Instruction.Syndrome
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

theorem spAlignmentFault_projection {W : Footprint} {sX s : State} {Is Iw : State → Prop}
    (h : Faults.ExecInvP W sX s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (Exc.spAlignmentFault.run s) := by
  have hw := h.1.1.1
  have user := hw.1.1.user
  have frame := hw.2.1
  let el := if el2At s.regs && hcrTge s.regs then EL2 else EL1
  have he : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    unfold el; split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  have on2 : el = EL2 → (el2Enabled s).1 = true := by
    rw [SimdAccess.el2EnabledSites s user.noAArch32Above user.aa64el0]
    unfold el
    split
    · rename_i hOn; exact fun _ => (Bool.and_eq_true_iff.mp hOn).1
    · intro h; cases h
  obtain ⟨rec, entry, t, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3Undef.routed_take_pf s hw.1 frame.1.1 frame.1.2.1 frame.2 el he
      on2 (by simp [EntryReportKind])
      (IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3CallSub.Exc.spAlign_handoff s user.el0 user.noAArch32Above
        user.aa64el0)
  change Exc.spAlignmentFault.run s = _ at run
  refine runOK2P_of_taken run fun _ => ⟨⟨spe, ss⟩, Eq.trans ?_ (Faults.projRegs_of_execInvP h)⟩
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ t take)
  rw [eq, projRegs_congr same.1, projRegs_pc_el0 user.el0]

theorem alignCheck_projection [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    {W : Footprint} {sX s : State} (Is Iw : State → Prop)
    (h : Faults.ExecInvP W sX s) :
    RunOK2 Is Iw (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (Exc.spAlignmentFault.run s) ∧
    ∀ (va : BitVec 64) (acc : AccessDescriptor),
      acc.ls64 = false → (acc.acctype == .AccessType_IFETCH) = false →
      RunOK2 Is Iw
        (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
        ((Exc.alignmentAbort va acc).run s) :=
  ⟨spAlignmentFault_projection h, alignmentAbort_projection h⟩

end IsaWitness.Release.Instruction.Syndrome
