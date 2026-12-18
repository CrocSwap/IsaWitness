/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Run
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Reading
public import IsaWitness.Release.Export.SeeResetView
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

namespace Ent
variable (e : Ent)

/-- The path never writes any callee-saved register or LR. -/
theorem g30_hi (i : Nat) (h1 : 19 ≤ i) (h2 : i < 31) : (e.gAt 30)[i] = e.g0[i] := by
  simp only [gAt, stepG, Vector.getElem_setIfInBounds]
  simp [show 0 ≠ i by omega, show 1 ≠ i by omega, show 8 ≠ i by omega,
    show 9 ≠ i by omega, show 10 ≠ i by omega]

end Ent

theorem pcAt0 (b : BitVec 64) (s : State) : (chosen b s).pcAt 0 = b + foEntry := by
  rw [pcAt_split _ 0 (by decide), show pcOf (idx 0) = foEntry by decide]
  rfl

/-- **The memory frame**, modulo the TBI tag (D2473: from `Inv.fr`). -/
theorem memFrame [IsaWitness.ModelIface.Step.StepFacts] {e : Ent} {s t : State}
    (_h0 : Inv e s 0 s) (h30 : Inv e s 30 t) :
    KitMem.OwnWritesView s t (KitMem.TagClosed e.foot) := by
  intro x hx hf
  rw [← SeeResetView.el0ReadByte?_seeReset t, ← SeeResetView.el0ReadByte?_seeReset s]
  refine h30.fr x hx (fun r hr hin => hf ?_)
  obtain ⟨j, hj, htag⟩ := hin
  exact ⟨r.1 + BitVec.ofNat 64 j, ⟨r, hr, j, hj, rfl⟩, htag⟩

/-- **The system frame.** -/
theorem sysFrame {e : Ent} {s t : State} (h30 : Inv e s 30 t) : SysFrame s t := h30.sys

/-- **The ABI frame.** -/
theorem abiFrame {e : Ent} {s t : State}
    (h0 : Inv e s 0 s) (h30 : Inv e s 30 t)
    (hel : s.regs.PSTATE.EL = 0#2) : AbiFrame s t := by
  refine ⟨fun i hi h19 => ?_, ?_, ?_⟩
  · rw [h30.gpr, h0.gpr, e.g30_hi i h19 hi]
    rfl
  · rw [h30.sp, h0.sp]
    simp [Ent.spAt]
  · have h := congrArg (fun q : Regs => q.PSTATE.EL)
      (h30.sys (Loc.pstate .EL) (by simp [sysLocs, S3RebuildCfg.rebuildLocs, S3RebuildCfg.rLocs]))
    simp only [Loc.copy] at h
    exact h.symm.trans hel

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
