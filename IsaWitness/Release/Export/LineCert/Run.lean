/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.LineCert.Rebuild
public import IsaWitness.Release.Export.LineCert.Progress
/-!
# `Release.Export.LineCert.Run`: the run of any straight-line line, from `Inv 0`

`line_fromR` (l6-contract's W4a `W4aCardRun.line_fromR`, generic in the step relation, moved here
unchanged): per-index body steps, the last step and progress give `RunG step n s t` with `t` at
the exit. `line_run` instantiates it at `UserCycle` with the generic `Inv`: the `Ready` half of the
body step from `rebuild_of_next`, progress from `progress`; the caller supplies the register half
(`hregs`, from the per-word step lemmas), the last step (`hlast`), the rebuild obligations
(`hav`, `hw`, `hN`, `hS`), the arms (`harm`, `hnr`) and that the oracle `Q` is kept.
`line_prefix`, `line_all` and `line_run_all` are the universal companions (reviewer-2 MED): EVERY
run of length `n` ends at the exit, and every shorter run stays on the line.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)

namespace IsaWitness.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

theorem runG_snoc {step : State → State → Prop} {m : Nat} {s u t : State}
    (r : RunG step m s u) (h : step u t) : RunG step (m + 1) s t := by
  induction r with
  | zero => exact .succ h (.zero _)
  | succ h1 _ ih => exact .succ h1 (ih h)

/-- **The line run** for any step relation (l6's `line_fromR`). -/
theorem line_fromR (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) :
    ∀ (j k : Nat) (s : State), k + j = n - 1 → k < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      ∃ t, RunG step (j + 1) s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro j
  induction j with
  | zero =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    have hq' := hkeep k s u hk hpc hI hu hq
    have hk1 : k = n - 1 := by omega
    subst hk1
    obtain ⟨hret, hf⟩ := hlast s u hpc hI hu
    exact ⟨u, RunG.succ hu (RunG.zero u), hret, hf, hq'⟩
  | succ j ih =>
    intro k s hkj hk hpc hI hq
    obtain ⟨u, hu⟩ := hprog (base + BitVec.ofNat 64 (4 * k)) s ⟨k, hk, rfl⟩ hpc
      (Or.inl ⟨k, hk, rfl, hI⟩) hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI hu
    obtain ⟨t, hrt, hret, hf, hqt⟩ :=
      ih (k + 1) u (by omega) (by omega) hpu hIu (hkeep k s u hk hpc hI hu hq)
    exact ⟨t, RunG.succ hu hrt, hret, hf, hqt⟩

/-- Peel the last step off a run. -/
theorem runG_unsnoc {step : State → State → Prop} :
    ∀ {m : Nat} {s t : State}, RunG step (m + 1) s t → ∃ u, RunG step m s u ∧ step u t := by
  intro m
  induction m with
  | zero =>
    intro s t r
    cases r with
    | succ h r0 => cases r0; exact ⟨s, .zero s, h⟩
  | succ m ih =>
    intro s t r
    cases r with
    | succ h r' =>
      obtain ⟨v, rv, hv⟩ := ih r'
      exact ⟨v, .succ h rv, hv⟩

/-- **Every prefix of every run stays on the line** (for any step relation): from index `k` with
`Inv k` and `Q`, any `m`-step run with `k + m < n` ends at index `k + m` with `Inv (k + m)` and
`Q`. Uses only the universal body step and the oracle keep. -/
theorem line_prefix (step : State → State → Prop) (base : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t) :
    ∀ {m : Nat} {s t : State}, RunG step m s t → ∀ k, k + m < n →
      s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s → Q s →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + m)) ∧ Inv (k + m) t ∧ Q t := by
  intro m s t r
  induction r with
  | zero s => intro k _ hpc hI hq; exact ⟨hpc, hI, hq⟩
  | @succ m s u t h r ih =>
    intro k hk hpc hI hq
    obtain ⟨hpu, hIu⟩ := hbody k s u (by omega) hpc hI h
    have hqu := hkeep k s u (by omega) hpc hI h hq
    obtain ⟨hpt, hIt, hqt⟩ := ih (k + 1) (by omega) hpu hIu hqu
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact ⟨hpt, hIt, hqt⟩

/-- **Every run of length `n` from the entry ends at the exit** (for any step relation; the
universal companion of `line_fromR`, reviewer-2 MED): with `Inv 0` and `Q` at `base`, every
`n`-step run reaches `ret` with `Fin` and `Q`. -/
theorem line_all (step : State → State → Prop) (base ret : BitVec 64) (n : Nat) (hn : 0 < n)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k u →
      step u t → Q u → Q t)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∀ t, RunG step n s t → t.regs._PC = ret ∧ Fin t ∧ Q t := by
  intro t r
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u, ru, hu⟩ := runG_unsnoc r
  have hpc0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by simpa using hpc
  obtain ⟨hpu, hIu, hqu⟩ :=
    line_prefix step base (m + 1) Inv Q hbody hkeep ru 0 (by omega) hpc0 h0 hq
  rw [Nat.zero_add] at hpu hIu
  obtain ⟨hret, hf⟩ := hlast u t (by rw [Nat.add_sub_cancel]; exact hpu)
    (by rw [Nat.add_sub_cancel]; exact hIu) hu
  exact ⟨hret, hf, hkeep m u t (by omega) hpu hIu hu hqu⟩

section Run
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)
  (Regs : Nat → Vector (BitVec 64) 31 → Prop)

/-- **The run of a straight-line line under `QuietPend`**: from `Inv 0` at `base`, `n` user
cycles to `ret` with `Fin`. -/
theorem line_run (n : Nat) (hn : 0 < n) (base ret : BitVec 64) (Fin : State → Prop)
    (hout : ¬ InLine base n ret)
    (harm : ∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k))
    (hnr : ∀ k, k < n → NonRaiserWord (words k) = true)
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t))
    (hregs : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv I hI (real := real) inv words Site Regs 0 s)
    (hq : QuietPend s.regs) :
    ∃ t, RunG (UserCycle real inv) n s t ∧ t.regs._PC = ret ∧ Fin t ∧ QuietPend t.regs := by
  have hR := rebuild_of_next I hI inv words Site n (Inv I hI (real := real) inv words Site Regs)
    (fun _ _ h => h.2) hav hw hN hS
  have hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
        Inv I hI (real := real) inv words Site Regs (k + 1) t := fun k s t hk hpc hI' hc =>
    ⟨(hregs k s t hk hpc hI' hc).1, (hregs k s t hk hpc hI' hc).2, hR k s t hk hI' hc⟩
  have hrun := line_fromR (UserCycle real inv) base ret n
    (Inv I hI (real := real) inv words Site Regs) Fin (fun s => QuietPend s.regs) hbody hlast
    (progress I hI inv words n Site Regs base ret Fin hout harm hnr) hkeep (n - 1) 0 s
    (by omega) hn (by simpa using hpc) h0 hq
  obtain ⟨t, hrt, hret, hf, hqt⟩ := hrun
  exact ⟨t, by rwa [show n - 1 + 1 = n by omega] at hrt, hret, hf, hqt⟩


/-- **Every run of a straight-line line ends at the exit** (reviewer-2 MED: the universal
companion of `line_run`; with `progress`, the line both runs and cannot leave): from `Inv 0` at
`base` with `QuietPend`, every `n` user cycles end at `ret` with `Fin` and `QuietPend`, and every
shorter run stays on the line (`line_prefix`). Needs no progress hypotheses. -/
theorem line_run_all (n : Nat) (hn : 0 < n) (base ret : BitVec 64) (Fin : State → Prop)
    (hav : ∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < n →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t))
    (hregs : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t)
    (hkeep : ∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv I hI (real := real) inv words Site Regs 0 s)
    (hq : QuietPend s.regs) :
    (∀ t, RunG (UserCycle real inv) n s t → t.regs._PC = ret ∧ Fin t ∧ QuietPend t.regs) ∧
    (∀ m t, m < n → RunG (UserCycle real inv) m s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * m) ∧
        Inv I hI (real := real) inv words Site Regs m t ∧ QuietPend t.regs) := by
  have hR := rebuild_of_next I hI inv words Site n (Inv I hI (real := real) inv words Site Regs)
    (fun _ _ h => h.2) hav hw hN hS
  have hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
        Inv I hI (real := real) inv words Site Regs (k + 1) t := fun k s t hk hpc hI' hc =>
    ⟨(hregs k s t hk hpc hI' hc).1, (hregs k s t hk hpc hI' hc).2, hR k s t hk hI' hc⟩
  have hpc0 : s.regs._PC = base + BitVec.ofNat 64 (4 * 0) := by simpa using hpc
  refine ⟨line_all (UserCycle real inv) base ret n hn
    (Inv I hI (real := real) inv words Site Regs) Fin (fun s => QuietPend s.regs) hbody hlast
    hkeep s hpc h0 hq, fun m t hm r => ?_⟩
  have := line_prefix (UserCycle real inv) base n (Inv I hI (real := real) inv words Site Regs)
    (fun s => QuietPend s.regs) hbody hkeep r 0 (by omega) hpc0 h0 hq
  rw [Nat.zero_add] at this
  exact this

end Run
end IsaWitness.Release.Export.LineCert
