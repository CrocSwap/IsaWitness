/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle

/-!
# `Release.TwoRun.CycleFrame`: pairing the instruction frame (C6 piece 2a, D1678)

Pairs the steps of `userBody` around the fetched instruction, along signed S3's decomposition
(`CycleOutcome.instr`: `ReachFetch`, `__FetchInstr`, `userMid`, the form, `EndOfInstructionPost`),
on the state-invariant layer (`SLab`):
* `userPrefix_spair`: under `EdesrZero` (from the state invariant) both runs draw the same encoding
  and word (fixed labels 7637 / 7638, public choice state: `CC-TR-UNKNOWN`) and set
  `EDSCR.PipeAdv`. `_EDSCR` is kept secret (nothing public overlaps it), so the label is unchanged.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.ModelIface.Step.TwoRun (prefixDrawn userPrefix_run pipe_frames)
set_option autoImplicit false

/-- `userPrefix` pairs with itself: the same drawn encoding and word, no events, `SLow S` kept,
when `S` keeps `_EDSCR` secret and its invariants survive the `EDSCR.PipeAdv` write. -/
theorem userPrefix_spair [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {er : Event → Event} {S Se : SLab}
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinv : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s)) :
    SPairM er S Se S Eq userPrefix userPrefix := by
  intro s s' h
  unfold SPairAt
  rw [userPrefix_run s (hz s h.2.1), userPrefix_run s' (hz s' h.2.2)]
  refine ⟨by rw [h.1.choice], ⟨[], [], by simp [setReg], by simp [setReg], rfl⟩, ?_,
    hsinv s h.2.1, hsinv s' h.2.2⟩
  exact IsaWitness.Forms.TwoRun.low_setRegs (g := fun _ r => pipeReg.set () r)
    (g' := fun _ r => pipeReg.set () r) (fun _ => pipe_frames) (fun _ => pipe_frames)
    (fun l hl => ⟨hl, fun w hw => by simp at hw; subst hw; exact hno l hl⟩) (fun _ h => h)
    (fun s h => hinv _ h) (fun s h => hinv _ h) s s' h.1

end IsaWitness.Release.TwoRun
