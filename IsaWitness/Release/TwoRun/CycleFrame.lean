/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Tools.STwoRun
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Step.Export.TwoRunCycle
public import IsaWitness.Release.TwoRun.CyclePrologue

/-!
# `Release.TwoRun.CycleFrame`: pairing the instruction frame (C6 piece 2a, D1678)

Pairs the steps of `userBody` around the fetched instruction, along signed S3's decomposition
(`CycleOutcome.instr`: `ReachFetch`, `__FetchInstr`, `userMid`, the form, `EndOfInstructionPost`),
on the state-invariant layer (`SLab`):
* `userPrefix_spair`: under `EdesrZero` (from the state invariant) both runs draw the same encoding
  and word (fixed labels 7637 / 7638, public choice state: `CC-TR-UNKNOWN`) and set
  `EDSCR.PipeAdv`. `_EDSCR` is kept secret (nothing public overlaps it), so the label is unchanged.
* `userFetchAddr_spair`: in AArch64 with `_PC` public, both runs return the same fetch address and
  write the same constants (`ShouldAdvanceIT := false`, `ShouldAdvanceSS := true`).
* `reachFetch_spair`: S3's `ReachFetch` (prologue, `userPrefix`, `userFetchAddr`) from an `SLow S`
  pair in BOTH runs (D1698: both interrupt polls returned `false`) draws the same pair and ends
  `SLow S`, with equal observations.
-/

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open IsaWitness.ModelIface.Step.TwoRun (prefixDrawn userPrefix_run pipe_frames fetchAddrSet
  fetchAddrFp userFetchAddr_run' fetchAddr_frames fetchAddr_agree)
open IsaWitness.Std.Cycle (ReachFetch resetCheck)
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

/-- `userFetchAddr` pairs with itself: the same address (`_PC` public), the same constant writes. -/
theorem userFetchAddr_spair [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [A : IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {er : Event → Event} {S Se : SLab}
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hfp : ∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinv : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinv : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs }) :
    SPairM er S Se S Eq userFetchAddr userFetchAddr := by
  intro s s' h
  unfold SPairAt
  rw [userFetchAddr_run' s (ha64 s h.2.1), userFetchAddr_run' s' (ha64 s' h.2.2)]
  refine ⟨A.agree_PC h.1.regs hpc, ⟨[], [], by simp, by simp, rfl⟩, ?_, hsinv s h.2.1,
    hsinv s' h.2.2⟩
  exact IsaWitness.Forms.TwoRun.low_setRegs_pub (g := fun _ r => fetchAddrSet r)
    (g' := fun _ r => fetchAddrSet r) (fun _ => fetchAddr_frames) (fun _ => fetchAddr_frames)
    (fun s s' _ => fetchAddr_agree s.regs s'.regs)
    (fun l hl => (hfp l hl).imp id (fun hw => ⟨hl, hw⟩)) (fun _ h => h)
    (fun s h => hinv _ h) (fun s h => hinv _ h) s s' h.1

/-- Read a pairing at two known results. -/
theorem spairAt_ok {ε α β : Type} {er : Event → Event} {Se S' : SLab} {V : α → β → Prop}
    {m : EStateM ε State α} {m' : EStateM ε State β} {s s' t t' : State} {a : α} {b : β}
    (h : SPairAt er Se S' V m m' s s') (e : m s = .ok a t) (e' : m' s' = .ok b t') :
    V a b ∧ SameObs er s t s' t' ∧ SLow S' t t' := by
  unfold SPairAt at h
  rw [e, e'] at h
  exact h

/-- S3's `ReachFetch` in both runs from an `SLow S` pair (both polls `false`, D1698): the same
drawn pair, equal observations, `SLow S` at the fetch. -/
theorem reachFetch_spair [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.Agree.Facts]
    {er : Event → Event} {S : SLab}
    (huser : ∀ s, S.sinv s → Debug.UserCtx s)
    (htme : ∀ s, S.sinv s → featureAt s.regs .FEAT_TME = false)
    (hchoice : ∀ req, TpiChoicePair S req)
    (hbtt : ∀ s, S.sinv s → BttNotReset s.regs)
    (hz : ∀ s, S.sinv s → EdesrZero s.regs)
    (hno : ∀ l ∈ S.lab.pub, (Loc.bBitVec_32 ._EDSCR).overlaps l = false)
    (hinvP : ∀ r, S.lab.inv r → S.lab.inv (pipeReg.set () r))
    (hsinvP : ∀ s, S.sinv s → S.sinv (setReg pipeReg () s))
    (ha64 : ∀ s, S.sinv s → s.regs.PSTATE.nRW = 0#1) (hpc : Loc.field ._PC ∈ S.lab.pub)
    (hfp : ∀ l ∈ S.lab.pub, l ∈ fetchAddrFp ∨ ∀ w ∈ fetchAddrFp, w.overlaps l = false)
    (hinvF : ∀ r, S.lab.inv r → S.lab.inv (fetchAddrSet r))
    (hsinvF : ∀ s, S.sinv s → S.sinv { s with regs := fetchAddrSet s.regs })
    {s s' s4 s4' : State} {drawn drawn' : __InstrEnc × BitVec 32} (h : SLow S s s')
    (hr : ReachFetch s s4 drawn) (hr' : ReachFetch s' s4' drawn') :
    drawn = drawn' ∧ SameObs er s s4 s' s4' ∧ SLow S s4 s4' := by
  obtain ⟨req, s0, s1, s2, s3, e0, e1, e2, e3, e4⟩ := hr
  obtain ⟨req', s0', s1', s2', s3', e0', e1', e2', e3', e4'⟩ := hr'
  obtain ⟨hq, o0, h0⟩ := spairAt_ok (cycleDraws_spair (er := er) (Se := S) s s' h) e0 e0'
  subst hq
  obtain ⟨-, o1, h1⟩ := spairAt_ok (takePending_spair_instr (er := er) (Se := S) huser htme
    (hchoice req) h0 e1 e1') e1 e1'
  obtain ⟨-, o2, h2⟩ := spairAt_ok (resetCheck_spair (er := er) (Se := S) hbtt s1 s1' h1) e2 e2'
  obtain ⟨hd, o3, h3⟩ := spairAt_ok (userPrefix_spair (er := er) (Se := S) hz hno hinvP hsinvP
    s2 s2' h2) e3 e3'
  have e4a := userFetchAddr_run' s3 (ha64 s3 h3.2.1)
  have e4b := userFetchAddr_run' s3' (ha64 s3' h3.2.2)
  obtain ⟨-, o4, h4⟩ := spairAt_ok (userFetchAddr_spair (er := er) (Se := S) ha64 hpc hfp hinvF
    hsinvF s3 s3' h3) e4a e4b
  rw [e4a] at e4
  rw [e4b] at e4'
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj e4
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj e4'
  exact ⟨hd, ((((o0.trans o1).trans o2).trans o3).trans o4), h4⟩

end IsaWitness.Release.TwoRun
