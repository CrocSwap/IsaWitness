/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Run
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false



/-- **The memory frame**, modulo the TBI tag (D2473: from `Inv.fr`). -/
theorem memFrame [IsaWitness.ModelIface.Step.StepFacts] {e : Ent} {s t : State}
    (_h0 : Inv e s 0 s) (h27 : Inv e s 27 t) :
    KitMem.OwnWritesView s t (KitMem.TagClosed e.foot) := by
  intro x hx hf
  rw [← SeeResetView.el0ReadByte?_seeReset t, ← SeeResetView.el0ReadByte?_seeReset s]
  refine h27.fr x hx (fun r hr hin => hf ?_)
  obtain ⟨j, hj, htag⟩ := hin
  exact ⟨r.1 + BitVec.ofNat 64 j, ⟨r, hr, j, hj, rfl⟩, htag⟩

/-- **The system frame.** -/
theorem sysFrame {e : Ent} {s t : State} (h27 : Inv e s 27 t) : SysFrame s t := h27.sys

/-- **The ABI frame.** -/
theorem abiFrame {e : Ent} {s t : State}
    (h0 : Inv e s 0 s) (h27 : Inv e s 27 t)
    (hel : s.regs.PSTATE.EL = 0#2) : AbiFrame s t := by
  refine ⟨fun i hi h27i => ?_, ?_, ?_⟩
  · rw [h27.gpr, h0.gpr, e.g27_hi i h27i hi]
    rfl
  · rw [h27.sp, h0.sp]
    simp [Ent.spAt]
  · have h := congrArg (fun q : Regs => q.PSTATE.EL)
      (h27.sys (Loc.pstate .EL) (by simp [sysLocs, S3RebuildCfg.rebuildLocs, S3RebuildCfg.rLocs]))
    simp only [Loc.copy] at h
    exact h.symm.trans hel


end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
