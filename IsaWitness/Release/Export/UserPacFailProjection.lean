/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserPacEntryProjection
public import IsaWitness.ModelIface.Step.Export.UserPacFail

open IsaWitness.Cycle.Proof.User
@[expose] public noncomputable section
open IsaWitness.Std.Regime
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Release.Export.UserEntry
set_option autoImplicit false

variable
  [hV : IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

theorem pacFail_proj {sX s : State} (h : ExecW sX s) (hp : projRegs s = projRegs sX)
    (code : BitVec 2) :
    ∃ out, AArch64_PACFailException code s = .error (.User (.Error_ExceptionTaken ())) out ∧
      CycleEpilogueReady out ∧ projRegs out = projRegs sX := by
  have user := h.1.1.user
  have frame := h.2.1
  obtain ⟨el, rec, entry, t, he, same, ctx, quiet, take, run, ht, hr, spe, ss⟩ :=
    IsaWitness.ModelIface.Step.S3Undef.pacFail_take s h.1 frame.1.1 frame.1.2.1 frame.2 code
  refine ⟨t, run, ⟨spe, ss⟩, Eq.trans ?_ hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, fp, _⟩ := id hr
  have kept := entryKept_of_receipt (extra := []) (s := entry.regs) (t := t.regs)
    he rfl (by simpa only [List.append_nil] using fp)
  have eq := projRegs_of_receipt (sub := Iesb.entrySub) (rec := rec) (ret := s.regs._PC)
    (off := 0) (s := entry) (M := fun a b => b.mem = a.mem ∧ b.tags = a.tags)
    (by rw [same.1]; exact user.el0) (by rw [same.1]; exact user.aarch64) he ht hr kept
    (hV.low el rec _ _ entry ctx quiet _ t take)
  rw [eq, projRegs_congr same.1, projRegs_pc_el0 user.el0]

end IsaWitness.Release.Export.UserEntry
