/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
public import IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STXR
import all IsaWitness.Std.Forms.LoadStore.Exclusive.STLXR
import all IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU
import all IsaWitness.Std.Kit.Memory.Internal.Exclusive
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Align
import all IsaWitness.Std.Kit.Memory.Internal.MemStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Base.Draw

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleStxrMonitorReceipt`: Reached monitor-site readback for `STXR`/`STLXR`

Links the exact decoded execution (`__DecodeA64`) of release `STXR` and `STLXR` forms to the
reached exclusive-monitor site (`AArch64_ExclusiveMonitorsPass ea width`) and the normalized V2
attempt tuple (`exclStoreAttempt ea width` / `exclStoreObservedTrace ea width`), covering:

1. **CU overlap suppression (`Unpredictable_DATAOVERLAP` / `Unpredictable_BASEOVERLAP`)**:
   when `pairAction rank` selects `.stop` (`Constraint_NOP` → `.Error_ExceptionTaken ()`) or
   `.undefined` (`Constraint_UNDEF` → `.Error_Undefined ()`), the readback returns `none` and
   execution raises an error before any monitor call (zero memory events when BTI does not fault).
2. **Pre-monitor BTI / SP-alignment fault**:
   when `eodW` triggers `btiFault` or `Rn = 31` triggers `spBad`, the readback returns `none`.
3. **Reached monitor site (including `rn_unknown` and `rt_unknown`)**:
   when the monitor site is reached, `exclStoreMonitorSiteOf` deterministically yields the exact
   `(ea, width, preState, rnUnk, rtUnk)` passed to `AArch64_ExclusiveMonitorsPass ea width`, with:
   * `width = dbytes dsz` (`4` for 32-bit `STXR`/`STLXR`, `8` for 64-bit `STXR`/`STLXR`),
   * `ea` = `SP_EL0` (`Rn = 31`), oracle draw `(Undef.bits 64).run (nextLabel 6 _) (bumpState 6 _)`
     (`rn_unknown = true`), or `X[Rn]` (`rn_unknown = false`),
   * `preState.events = s.events` and `preState.mem = s.mem` (zero events prior to monitor site),
   * exact link to `AArch64_ExclusiveMonitorsPass ea width preState` and (when `passed = true`)
     `Mem_set ea width acc d postMonitorState` at the same `(ea, width)`, and
   * normalized V2 observation `exclStoreObservedTrace ea width = [exclStoreAttempt ea width]`.
-/

namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.EodCases
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU
open IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Forms.LoadStore.Exclusive

set_option autoImplicit false
set_option maxHeartbeats 400000

/-- Reached `STXR`/`STLXR` exclusive-monitor site receipt proposition:
links the reached `(ea, width, preState, passed, postMonitorState)` and normalized V2 attempt
tuple `exclStoreAttempt ea width` to `AArch64_ExclusiveMonitorsPass ea width preState`,
and on monitor-pass (`passed = true`) to `Mem_set ea width` at the exact same `(ea, width)`,
while on monitor-fail (`passed = false`) to the `speSetDataVATail ea` continuation. -/
def ExclStoreMonitorReceipt (acqrel : Bool) (Rs : BitVec 5)
    (ea : BitVec 64) (width : Nat) (preState : State) (passed : Bool) (postMonitorState t : State) : Prop :=
  AArch64_ExclusiveMonitorsPass ea width preState = .ok passed postMonitorState ∧
  (passed = true →
    ∃ (acc : AccessDescriptor) (d : BitVec (width * 8)) (u_wr : State),
      Mem_set ea width acc d postMonitorState = .ok () u_wr) ∧
  (passed = false →
    (speSetDataVATail ea
      (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
        (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))).run postMonitorState = .ok () t)

/-- Deterministic evaluator for a single CU overlap step (`site 1193` or `site 1190`).
Returns `none` when `pairAction rank` selects `.stop` (`Constraint_NOP`) or `.undefined`
(`Constraint_UNDEF`), and `some (unk, s')` when execution transfers to the continuation. -/
noncomputable def cuStepEval (site : Nat) (overlap : Bool) (s : State) : Option (Bool × State) :=
  if overlap then
    match (Undef.range 0 2).run (nextLabel site s) (bumpState site s) with
    | .ok rank s' =>
      match pairAction rank with
      | .transfer unk => some (unk, s')
      | .stop | .undefined => none
    | .error _ _ => none
  else some (false, s)

/-- Deterministic evaluator for `exclBaseProg Rn rn_unk`, returning `none` on SP-alignment fault
and `some (ea, s')` otherwise (including the `rn_unknown` oracle draw at site `6`). -/
noncomputable def exclBaseEval (Rn : BitVec 5) (rn_unk : Bool) (s : State) : Option (BitVec 64 × State) :=
  if Rn.toNat = 31 then
    let s' := skipState (regime0Sites s.regs ++ [667]) (bumpState 1352 s)
    if spBad s'.regs then none
    else some (s'.regs.SP_EL0, s')
  else if rn_unk then
    match (Undef.bits 64).run (nextLabel 6 s) (bumpState 6 s) with
    | .ok ea s' => some (ea, s')
    | .error _ _ => none
  else some (rd64 Rn s.regs, s)

/-- Deterministic evaluator for the store-data step (`rt_unknown` oracle draw or register peek). -/
noncomputable def exclDataEval (dsz : Nat) (rt_unk : Bool) (Rt : BitVec 5) (s : State) :
    Option (BitVec dsz × State) :=
  if rt_unk then
    match (Undef.bits dsz).run (nextLabel 6 s) (bumpState 6 s) with
    | .ok d s' => some (d, s')
    | .error _ _ => none
  else some (storeData dsz Rt s.regs, s)

/-- Exact deterministic pre-monitor site readback for `exclStoreCUProg`.
Returns `none` when a CU overlap (`Constraint_NOP` / `Constraint_UNDEF`), BTI fault, or
SP-alignment fault suppresses the monitor attempt; returns `some (ea, dbytes dsz, preState, rnUnk, rtUnk)`
when `AArch64_ExclusiveMonitorsPass ea (dbytes dsz)` is genuinely reached at `preState`
(including `rn_unknown` oracle-drawn `ea`). -/
noncomputable def exclStoreMonitorSiteOf
    (bti : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s : State) :
    Option (BitVec 64 × Nat × State × Bool × Bool) :=
  match cuStepEval 1193 (Rs.toNat == Rt.toNat) s with
  | none => none
  | some (rt_unk, s1) =>
    match cuStepEval 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) s1 with
    | none => none
    | some (rn_unk, s2) =>
      if bti && btiFault s2 then none
      else
        let s3 := skipState (accSites s2.regs) (bumpState 769 (bumpState 4436 (bumpState 4435 s2)))
        match exclBaseEval Rn rn_unk s3 with
        | none => none
        | some (ea, s4) =>
          match exclDataEval dsz rt_unk Rt s4 with
          | none => none
          | some (_, s5) => some (ea, dbytes dsz, s5, rn_unk, rt_unk)

/-- Reached `(ea, width)` readback for `exclStoreCUProg` (`none` on CU no-attempt / pre-monitor fault). -/
noncomputable def exclStoreMonitorReadback
    (bti : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s : State) : Option (BitVec 64 × Nat) :=
  (exclStoreMonitorSiteOf bti dsz Rn Rs Rt s).map fun t => (t.1, t.2.1)

/-- Normalized V2 observed VA trace derived from the reached monitor-site readback:
`[exclStoreAttempt ea width]` when the monitor site is reached, `[]` when suppressed. -/
noncomputable def exclStoreObservedTraceOf
    (bti : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s : State) : List (Option Nat × Nat × Bool) :=
  match exclStoreMonitorReadback bti dsz Rn Rs Rt s with
  | none => []
  | some (ea, width) => exclStoreObservedTrace ea width

/-- Decoded-state monitor-site readback for `STXR` (`__DecodeA64` entry state `s`). -/
noncomputable def stxrMonitorSiteOf (x : STXR.Fields) (s : State) :
    Option (BitVec 64 × Nat × State × Bool × Bool) :=
  exclStoreMonitorSiteOf (featureAt s.regs .FEAT_BTI) (STXR.dsz x) x.Rn x.Rs x.Rt
    { s with regs := Register.SEE.set STXR.form.seeIndex s.regs }

/-- Decoded-state monitor-site readback for `STLXR` (`__DecodeA64` entry state `s`). -/
noncomputable def stlxrMonitorSiteOf (x : STLXR.Fields) (s : State) :
    Option (BitVec 64 × Nat × State × Bool × Bool) :=
  exclStoreMonitorSiteOf (featureAt s.regs .FEAT_BTI) (STLXR.dsz x) x.Rn x.Rs x.Rt
    { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs }

/-- Decoded-state `(ea, width)` readback for `STXR`. -/
noncomputable def stxrMonitorReadback (x : STXR.Fields) (s : State) : Option (BitVec 64 × Nat) :=
  (stxrMonitorSiteOf x s).map fun t => (t.1, t.2.1)

/-- Decoded-state `(ea, width)` readback for `STLXR`. -/
noncomputable def stlxrMonitorReadback (x : STLXR.Fields) (s : State) : Option (BitVec 64 × Nat) :=
  (stlxrMonitorSiteOf x s).map fun t => (t.1, t.2.1)

/-- Decoded-state normalized V2 observed VA trace for `STXR`. -/
noncomputable def stxrObservedTraceOf (x : STXR.Fields) (s : State) : List (Option Nat × Nat × Bool) :=
  exclStoreObservedTraceOf (featureAt s.regs .FEAT_BTI) (STXR.dsz x) x.Rn x.Rs x.Rt
    { s with regs := Register.SEE.set STXR.form.seeIndex s.regs }

/-- Decoded-state normalized V2 observed VA trace for `STLXR`. -/
noncomputable def stlxrObservedTraceOf (x : STLXR.Fields) (s : State) : List (Option Nat × Nat × Bool) :=
  exclStoreObservedTraceOf (featureAt s.regs .FEAT_BTI) (STLXR.dsz x) x.Rn x.Rs x.Rt
    { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs }

/-! ## Helper lemmas on state bumps, `Undef.run`, and sub-evaluators -/

private theorem skipState_events (ks : List Nat) (s : State) : (skipState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem skipState_mem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

private theorem undef_range02_eq (site : Nat) (s : State) :
    ∃ v : Int, (Undef.range 0 2).run (nextLabel site s) (bumpState site s) = .ok v (bumpState site s) :=
  undef_pure (.range 0 2) (show (0 : Int) ≤ 2 by decide) (nextLabel site s) (bumpState site s)

private theorem undef_bits_eq (site n : Nat) (s : State) :
    ∃ v : BitVec n, (Undef.bits n).run (nextLabel site s) (bumpState site s) = .ok v (bumpState site s) :=
  undef_pure (.bits n) trivial (nextLabel site s) (bumpState site s)

private theorem cuStep_of_some (site : Nat) (overlap bti : Bool) (k : Bool → Prog)
    (s s' : State) (unk : Bool)
    (h : cuStepEval site overlap s = some (unk, s')) :
    s'.events = s.events ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
    (cuStep site overlap bti k).run s = (k unk).run s' := by
  unfold cuStepEval at h
  unfold cuStep
  cases overlap with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    simp only [Prog.run_choose]
    obtain ⟨rank, hu⟩ := undef_range02_eq site s
    rw [hu] at h ⊢
    dsimp only at h ⊢
    cases hp : pairAction rank with
    | stop => simp only [hp] at h; cases h
    | undefined => simp only [hp] at h; cases h
    | transfer unk' =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem cuStep_of_none (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (s : State)
    (h : cuStepEval site overlap s = none)
    (hb : bti = false ∨ btiFault s = false) :
    ∃ e u, (cuStep site overlap bti k).run s = .error e u ∧ u.events = s.events := by
  unfold cuStepEval at h
  unfold cuStep
  cases overlap with
  | false => simp at h
  | true =>
    simp only [↓reduceIte] at h ⊢
    simp only [Prog.run_choose]
    obtain ⟨rank, hu⟩ := undef_range02_eq site s
    rw [hu] at h ⊢
    have hbu : bti = false ∨ btiFault (bumpState site s) = false := hb
    dsimp only at h ⊢
    cases hp : pairAction rank with
    | transfer _ => simp only [hp] at h; cases h
    | stop =>
      cases bti with
      | false => exact ⟨_, bumpState site s, rfl, rfl⟩
      | true =>
        rcases hbu with hc | hf
        · cases hc
        · exact ⟨_, bumpState site s, by simp [eodW, Prog.run_test, hf]; rfl, rfl⟩
    | undefined =>
      cases bti with
      | false => exact ⟨_, bumpState site s, rfl, rfl⟩
      | true =>
        rcases hbu with hc | hf
        · cases hc
        · exact ⟨_, bumpState site s, by simp [eodW, Prog.run_test, hf]; rfl, rfl⟩

private theorem exclBase_of_some (Rn : BitVec 5) (rn_unk : Bool) (k : BitVec 64 → Prog)
    (s s' : State) (ea : BitVec 64)
    (h : exclBaseEval Rn rn_unk s = some (ea, s')) :
    s'.events = s.events ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
    (exclBaseProg Rn rn_unk k).run s = (k ea).run s' := by
  unfold exclBaseEval at h
  unfold exclBaseProg
  by_cases h31 : Rn.toNat = 31
  · simp only [h31, ↓reduceIte] at h ⊢
    let u := skipState (regime0Sites s.regs ++ [667]) (bumpState 1352 s)
    cases hsp : spBad u.regs with
    | true => simp [u, hsp] at h
    | false =>
      simp only [u, hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨skipState_events _ _, skipState_mem _ _, skipState_regs _ _, ?_⟩
      simp only [baseProg, h31, ↓reduceIte, spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test, Prog.run_peek]
      change (if spBad u.regs then _ else (k u.regs.SP_EL0).run u) = _
      rw [hsp]; rfl
  · simp only [h31, ↓reduceIte] at h ⊢
    cases rn_unk with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, by simp [baseProg, h31, Prog.run_peek]⟩
    | true =>
      simp only [↓reduceIte] at h ⊢
      simp only [Prog.run_choose]
      obtain ⟨v, hu⟩ := undef_bits_eq 6 64 s
      rw [hu] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl⟩

private theorem exclData_of_some (dsz : Nat) (rt_unk : Bool) (Rt : BitVec 5)
    (k : BitVec dsz → Prog) (s s' : State) (d : BitVec dsz)
    (h : exclDataEval dsz rt_unk Rt s = some (d, s')) :
    s'.events = s.events ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
    ((if rt_unk then Prog.choose 6 (.bits dsz) else Prog.peek (storeData dsz Rt)) k).run s =
      (k d).run s' := by
  unfold exclDataEval at h
  cases rt_unk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, by simp [Prog.run_peek]⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    simp only [Prog.run_choose]
    obtain ⟨v, hu⟩ := undef_bits_eq 6 dsz s
    rw [hu] at h ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Core `exclStoreCUProg` monitor-site receipt theorems -/

/-- Exact execution-reduction theorem: whenever `exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = some (ea, width, preState, rnUnk, rtUnk)`,
`exclStoreCUProg` reaches `AArch64_ExclusiveMonitorsPass ea width preState` with `width = dbytes dsz`,
`preState.events = s.events`, `preState.mem = s.mem`, and exact continuation on both monitor-pass
(`Mem_set ea width ...`) and monitor-fail (`speSetDataVATail ea ...`). -/
theorem exclStoreCUProg_monitorReceipt_of_some
    (bti acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s t : State)
    (ea : BitVec 64) (width : Nat) (preState : State) (rnUnk rtUnk : Bool)
    (hsite : exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = some (ea, width, preState, rnUnk, rtUnk))
    (hok : (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s = .ok () t) :
    width = dbytes dsz ∧
    preState.events = s.events ∧
    preState.mem = s.mem ∧
    exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [exclStoreAttempt ea width] ∧
    ∃ (passed : Bool) (postMonitorState : State),
      ExclStoreMonitorReceipt acqrel Rs ea width preState passed postMonitorState t := by
  have htrace : exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [exclStoreAttempt ea width] := by
    simp [exclStoreObservedTraceOf, exclStoreMonitorReadback, hsite, exclStoreObservedTrace]
  unfold exclStoreMonitorSiteOf at hsite
  unfold exclStoreCUProg at hok
  -- Step 1: CU DATAOVERLAP
  cases h1 : cuStepEval 1193 (Rs.toNat == Rt.toNat) s with
  | none => rw [h1] at hsite; cases hsite
  | some p1 =>
    rcases p1 with ⟨rt_u, s1⟩
    rw [h1] at hsite; dsimp only at hsite
    obtain ⟨he1, hm1, _, hrun1⟩ := cuStep_of_some 1193 _ bti _ s s1 rt_u h1
    rw [hrun1] at hok
    -- Step 2: CU BASEOVERLAP
    cases h2 : cuStepEval 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) s1 with
    | none => rw [h2] at hsite; cases hsite
    | some p2 =>
      rcases p2 with ⟨rn_u, s2⟩
      rw [h2] at hsite; dsimp only at hsite
      obtain ⟨he2, hm2, _, hrun2⟩ := cuStep_of_some 1190 _ bti _ s1 s2 rn_u h2
      rw [hrun2] at hok
      -- Step 3: BTI check in eodW
      cases hbti : (bti && btiFault s2) with
      | true => rw [hbti] at hsite; cases hsite
      | false =>
        rw [hbti] at hsite
        simp only [Bool.false_eq_true, ↓reduceIte] at hsite
        have heod : (eodW bti (exclStoreSingleProg acqrel dsz rn_u rt_u Rn Rs Rt)).run s2 =
            (exclStoreSingleProg acqrel dsz rn_u rt_u Rn Rs Rt).run s2 := by
          cases bti with
          | false => rfl
          | true =>
            simp only [Bool.true_and] at hbti
            simp [eodW, Prog.run_test, hbti]
        rw [heod] at hok
        -- Step 4: accExLDSTProg
        let s2b := bumpState 4436 (bumpState 4435 s2)
        let s3 := skipState (accSites s2.regs) (bumpState 769 s2b)
        simp only [exclStoreSingleProg, Prog.run_bump, accExLDSTProg, accDescProg_run] at hok
        change (exclBaseProg Rn rn_u _).run s3 = .ok () t at hok
        -- Step 5: exclBaseProg
        cases h5 : exclBaseEval Rn rn_u s3 with
        | none => rw [h5] at hsite; cases hsite
        | some p5 =>
          rcases p5 with ⟨ea', s4⟩
          rw [h5] at hsite; dsimp only at hsite
          obtain ⟨he5, hm5, _, hrun5⟩ := exclBase_of_some Rn rn_u _ s3 s4 ea' h5
          rw [hrun5] at hok
          -- Step 6: store data
          cases h6 : exclDataEval dsz rt_u Rt s4 with
          | none => rw [h6] at hsite; cases hsite
          | some p6 =>
            rcases p6 with ⟨d', s5⟩
            rw [h6] at hsite; dsimp only at hsite
            obtain ⟨he6, hm6, _, hrun6⟩ := exclData_of_some dsz rt_u Rt _ s4 s5 d' h6
            rw [hrun6] at hok
            -- Match hsite tuple
            simp only [Option.some.injEq, Prod.mk.injEq] at hsite
            rcases hsite with ⟨hea, hw, hs5, hrn, hrt⟩; subst ea'; subst width; subst s5; subst rn_u; subst rt_u
            have he_pre : preState.events = s.events := by
              rw [he6, he5, skipState_events]; exact he2.trans he1
            have hm_pre : preState.mem = s.mem := by
              rw [hm6, hm5, skipState_mem]; exact hm2.trans hm1
            -- Step 7: AArch64_ExclusiveMonitorsPass at s5!
            simp only [Prog.run_call, Call.run, Mem.Call.run] at hok
            cases hmon : AArch64_ExclusiveMonitorsPass ea (dbytes dsz) preState with
            | error _ _ => rw [hmon] at hok; cases hok
            | ok pass postMon =>
              rw [hmon] at hok
              dsimp only at hok
              refine ⟨rfl, he_pre, hm_pre, htrace, pass, postMon, hmon, ?_, ?_⟩
              · intro hpass
                subst hpass
                simp only [↓reduceIte, Prog.run_call, Call.run, Mem.Call.run] at hok
                cases hwr : Mem_set ea (dbytes dsz)
                    (accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31) (adDraw s2b) s2b.regs)
                    (Sail.BitVec.castWidth d') postMon with
                | error _ _ => rw [hwr] at hok; cases hok
                | ok _ u_wr => exact ⟨_, _, u_wr, hwr⟩
              · intro hfail
                subst hfail
                simpa only [Bool.false_eq_true, ↓reduceIte] using hok

/-- CU overlap no-attempt theorem: when either `Unpredictable_DATAOVERLAP` (`Rs = Rt`, site `1193`)
or `Unpredictable_BASEOVERLAP` (`Rs = Rn ∧ Rn ≠ 31`, site `1190`) selects `Constraint_NOP` or
`Constraint_UNDEF`, `exclStoreMonitorSiteOf` returns `none`, `exclStoreObservedTraceOf` is `[]`,
and `exclStoreCUProg` raises an error with zero memory events (no monitor attempt). -/
theorem exclStoreCUProg_cu_noAttempt
    (bti acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s : State)
    (hb : bti = false ∨ btiFault s = false)
    (hcu : cuStepEval 1193 (Rs.toNat == Rt.toNat) s = none ∨
      ∃ rt_u s1, cuStepEval 1193 (Rs.toNat == Rt.toNat) s = some (rt_u, s1) ∧
        cuStepEval 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) s1 = none) :
    exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = none ∧
    exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [] ∧
    ∃ e u, (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s = .error e u ∧ u.events = s.events := by
  rcases hcu with h1 | ⟨rt_u, s1, h1, h2⟩
  · have hsite : exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = none := by
      simp [exclStoreMonitorSiteOf, h1]
    have htr : exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [] := by
      simp [exclStoreObservedTraceOf, exclStoreMonitorReadback, hsite]
    exact ⟨hsite, htr, cuStep_of_none 1193 _ bti _ s h1 hb⟩
  · have hsite : exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = none := by
      simp [exclStoreMonitorSiteOf, h1, h2]
    have htr : exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [] := by
      simp [exclStoreObservedTraceOf, exclStoreMonitorReadback, hsite]
    obtain ⟨he1, _, hr1, hrun1⟩ := cuStep_of_some 1193 _ bti _ s s1 rt_u h1
    have hb1 : bti = false ∨ btiFault s1 = false := by
      rcases hb with hc | hf
      · exact .inl hc
      · right; unfold btiFault at hf ⊢; rw [hr1]; exact hf
    obtain ⟨e, u, herr, heu⟩ := cuStep_of_none 1190 _ bti _ s1 h2 hb1
    exact ⟨hsite, htr, e, u, by rw [exclStoreCUProg, hrun1, herr], heu.trans he1⟩

/-- Completeness on `.ok () t`: whenever `exclStoreCUProg` succeeds normally (with BTI not faulting
and SP aligned when `Rn = 31`), the monitor site is guaranteed to be reached (`exclStoreMonitorSiteOf = some ...`)
and yields the full `ExclStoreMonitorReceipt`. -/
theorem exclStoreCUProg_monitorReceipt_of_ok
    (bti acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5) (s t : State)
    (hb : bti = false ∨ btiFault s = false)
    (hsp : Rn.toNat ≠ 31 ∨ spBad s.regs = false)
    (hok : (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s = .ok () t) :
    ∃ (ea : BitVec 64) (width : Nat) (preState : State) (rnUnk rtUnk : Bool),
      exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = some (ea, width, preState, rnUnk, rtUnk) ∧
      width = dbytes dsz ∧
      preState.events = s.events ∧
      preState.mem = s.mem ∧
      exclStoreObservedTraceOf bti dsz Rn Rs Rt s = [exclStoreAttempt ea width] ∧
      ∃ (passed : Bool) (postMonitorState : State),
        ExclStoreMonitorReceipt acqrel Rs ea width preState passed postMonitorState t := by
  cases h1 : cuStepEval 1193 (Rs.toNat == Rt.toNat) s with
  | none =>
    obtain ⟨_, _, herr, _⟩ := cuStep_of_none 1193 _ bti _ s h1 hb
    rw [exclStoreCUProg, herr] at hok; cases hok
  | some p1 =>
    rcases p1 with ⟨rt_u, s1⟩
    obtain ⟨_, _, hr1, _⟩ := cuStep_of_some 1193 _ bti (fun _ => .done) s s1 rt_u h1
    have hb1 : bti = false ∨ btiFault s1 = false := by
      rcases hb with hc | hf
      · exact .inl hc
      · right; unfold btiFault at hf ⊢; rw [hr1]; exact hf
    cases h2 : cuStepEval 1190 ((Rs.toNat == Rn.toNat) && (Rn.toNat != 31)) s1 with
    | none =>
      obtain ⟨_, _, _, hrun1⟩ := cuStep_of_some 1193 _ bti _ s s1 rt_u h1
      obtain ⟨_, _, herr, _⟩ := cuStep_of_none 1190 _ bti _ s1 h2 hb1
      rw [exclStoreCUProg, hrun1, herr] at hok; cases hok
    | some p2 =>
      rcases p2 with ⟨rn_u, s2⟩
      obtain ⟨_, _, hr2, _⟩ := cuStep_of_some 1190 _ bti (fun _ => .done) s1 s2 rn_u h2
      have hb2 : (bti && btiFault s2) = false := by
        rcases hb1 with rfl | hf
        · rfl
        · have hf2 : btiFault s2 = false := by unfold btiFault at hf ⊢; rw [hr2]; exact hf
          simp [hf2]
      let s3 := skipState (accSites s2.regs) (bumpState 769 (bumpState 4436 (bumpState 4435 s2)))
      have hr3 : s3.regs = s.regs := by
        rw [skipState_regs]; exact hr2.trans hr1
      have h5 : ∃ ea s4, exclBaseEval Rn rn_u s3 = some (ea, s4) := by
        unfold exclBaseEval
        by_cases h31 : Rn.toNat = 31
        · simp only [h31, ↓reduceIte]
          have hsp_f : spBad (skipState (regime0Sites s3.regs ++ [667]) (bumpState 1352 s3)).regs = false := by
            rw [skipState_regs]
            change spBad s3.regs = false
            rw [hr3]
            rcases hsp with hne | hsp0
            · exact absurd h31 hne
            · exact hsp0
          simp [hsp_f]
        · simp only [h31, ↓reduceIte]
          cases rn_u with
          | false => exact ⟨_, _, rfl⟩
          | true =>
            obtain ⟨ea, hua⟩ := undef_bits_eq 6 64 s3
            exact ⟨ea, bumpState 6 s3, by simp [hua]⟩
      obtain ⟨ea, s4, h5eq⟩ := h5
      have h6 : ∃ d s5, exclDataEval dsz rt_u Rt s4 = some (d, s5) := by
        unfold exclDataEval
        cases rt_u with
        | false => exact ⟨_, _, rfl⟩
        | true =>
          obtain ⟨d, hud⟩ := undef_bits_eq 6 dsz s4
          exact ⟨d, bumpState 6 s4, by simp [hud]⟩
      obtain ⟨d, s5, h6eq⟩ := h6
      have hsite : exclStoreMonitorSiteOf bti dsz Rn Rs Rt s = some (ea, dbytes dsz, s5, rn_u, rt_u) := by
        simp [exclStoreMonitorSiteOf, h1, h2, hb2, s3, h5eq, h6eq]
      exact ⟨ea, dbytes dsz, s5, rn_u, rt_u, hsite,
        exclStoreCUProg_monitorReceipt_of_some bti acqrel dsz Rn Rs Rt s t ea (dbytes dsz) s5 rn_u rt_u hsite hok⟩

/-! ## Direct `__DecodeA64` receipts for release `STXR` and `STLXR` -/

private theorem stxr_decode_eq (real : Type) [SailReal real] (x : STXR.Fields) (pc : Int) (s : State)
    (hready : UserReady STXR.form s) :
    (__DecodeA64 (real := real) pc (STXR.encode x) : SailM Unit) s =
      (exclStoreCUProg (featureAt s.regs .FEAT_BTI) false (STXR.dsz x) x.Rn x.Rs x.Rt).run
        { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } := by
  obtain ⟨c, hc, hctx⟩ := EodCases.covers STXR.form STXR.prog STXR.form.seeIndex [] s hready
  have hstep : (__DecodeA64 (real := real) pc (STXR.encode x) : SailM Unit) s = (c.prog real x).run s :=
    STXR.step c hc real x pc s hready hctx
  rw [hstep]
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      have := hctx _ (List.Mem.head _); simpa [EodCases.caseB, Atom.holds] using this
    rw [hb]; rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = true := by
      have := hctx _ (List.Mem.head _); simpa [EodCases.caseB, Atom.holds] using this
    rw [hb]; rfl
  cases hc

private theorem stlxr_decode_eq (real : Type) [SailReal real] (x : STLXR.Fields) (pc : Int) (s : State)
    (hready : UserReady STLXR.form s) :
    (__DecodeA64 (real := real) pc (STLXR.encode x) : SailM Unit) s =
      (exclStoreCUProg (featureAt s.regs .FEAT_BTI) true (STLXR.dsz x) x.Rn x.Rs x.Rt).run
        { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } := by
  obtain ⟨c, hc, hctx⟩ := EodCases.covers STLXR.form STLXR.prog STLXR.form.seeIndex [] s hready
  have hstep : (__DecodeA64 (real := real) pc (STLXR.encode x) : SailM Unit) s = (c.prog real x).run s :=
    STLXR.step c hc real x pc s hready hctx
  rw [hstep]
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = false := by
      have := hctx _ (List.Mem.head _); simpa [EodCases.caseB, Atom.holds] using this
    rw [hb]; rfl
  rcases List.mem_cons.1 hc with rfl | hc
  · have hb : featureAt s.regs .FEAT_BTI = true := by
      have := hctx _ (List.Mem.head _); simpa [EodCases.caseB, Atom.holds] using this
    rw [hb]; rfl
  cases hc

private theorem btiFault_setSEE (v : Int) (s : State) :
    btiFault { s with regs := Register.SEE.set v s.regs } = btiFault s := rfl

private theorem spBad_setSEE (v : Int) (r : Regs) :
    spBad (Register.SEE.set v r) = spBad r := rfl

/-- Direct `__DecodeA64` reached monitor-site receipt for `STXR` (32-bit and 64-bit, BTI off/on,
including `rn_unknown` and `rt_unknown` overlap transfer branches). -/
theorem stxr_decode_monitorReceipt (real : Type) [SailReal real]
    (x : STXR.Fields) (pc : Int) (s t : State)
    (hready : UserReady STXR.form s)
    (hb : featureAt s.regs .FEAT_BTI = false ∨ btiFault s = false)
    (hsp : x.Rn.toNat ≠ 31 ∨ spBad s.regs = false)
    (hok : (__DecodeA64 (real := real) pc (STXR.encode x) : SailM Unit) s = .ok () t) :
    ∃ (ea : BitVec 64) (width : Nat) (preState : State) (rnUnk rtUnk : Bool),
      stxrMonitorSiteOf x s = some (ea, width, preState, rnUnk, rtUnk) ∧
      stxrMonitorReadback x s = some (ea, width) ∧
      width = dbytes (STXR.dsz x) ∧
      preState.events = s.events ∧
      preState.mem = s.mem ∧
      stxrObservedTraceOf x s = [exclStoreAttempt ea width] ∧
      ∃ (passed : Bool) (postMonitorState : State),
        ExclStoreMonitorReceipt false x.Rs ea width preState passed postMonitorState t := by
  rw [stxr_decode_eq real x pc s hready] at hok
  have hb' : featureAt s.regs .FEAT_BTI = false ∨
      btiFault { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } = false := by
    rwa [btiFault_setSEE]
  have hsp' : x.Rn.toNat ≠ 31 ∨ spBad (Register.SEE.set STXR.form.seeIndex s.regs) = false := by
    rwa [spBad_setSEE]
  obtain ⟨ea, width, preState, rnUnk, rtUnk, hsite, hw, he, hm, htr, hrec⟩ :=
    exclStoreCUProg_monitorReceipt_of_ok (featureAt s.regs .FEAT_BTI) false (STXR.dsz x)
      x.Rn x.Rs x.Rt { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } t hb' hsp' hok
  have hsite' : stxrMonitorSiteOf x s = some (ea, width, preState, rnUnk, rtUnk) := hsite
  exact ⟨ea, width, preState, rnUnk, rtUnk, hsite', by simp [stxrMonitorReadback, hsite'],
    hw, he, hm, htr, hrec⟩

/-- Direct `__DecodeA64` reached monitor-site receipt for `STLXR` (32-bit and 64-bit, BTI off/on,
including `rn_unknown` and `rt_unknown` overlap transfer branches). -/
theorem stlxr_decode_monitorReceipt (real : Type) [SailReal real]
    (x : STLXR.Fields) (pc : Int) (s t : State)
    (hready : UserReady STLXR.form s)
    (hb : featureAt s.regs .FEAT_BTI = false ∨ btiFault s = false)
    (hsp : x.Rn.toNat ≠ 31 ∨ spBad s.regs = false)
    (hok : (__DecodeA64 (real := real) pc (STLXR.encode x) : SailM Unit) s = .ok () t) :
    ∃ (ea : BitVec 64) (width : Nat) (preState : State) (rnUnk rtUnk : Bool),
      stlxrMonitorSiteOf x s = some (ea, width, preState, rnUnk, rtUnk) ∧
      stlxrMonitorReadback x s = some (ea, width) ∧
      width = dbytes (STLXR.dsz x) ∧
      preState.events = s.events ∧
      preState.mem = s.mem ∧
      stlxrObservedTraceOf x s = [exclStoreAttempt ea width] ∧
      ∃ (passed : Bool) (postMonitorState : State),
        ExclStoreMonitorReceipt true x.Rs ea width preState passed postMonitorState t := by
  rw [stlxr_decode_eq real x pc s hready] at hok
  have hb' : featureAt s.regs .FEAT_BTI = false ∨
      btiFault { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } = false := by
    rwa [btiFault_setSEE]
  have hsp' : x.Rn.toNat ≠ 31 ∨ spBad (Register.SEE.set STLXR.form.seeIndex s.regs) = false := by
    rwa [spBad_setSEE]
  obtain ⟨ea, width, preState, rnUnk, rtUnk, hsite, hw, he, hm, htr, hrec⟩ :=
    exclStoreCUProg_monitorReceipt_of_ok (featureAt s.regs .FEAT_BTI) true (STLXR.dsz x)
      x.Rn x.Rs x.Rt { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } t hb' hsp' hok
  have hsite' : stlxrMonitorSiteOf x s = some (ea, width, preState, rnUnk, rtUnk) := hsite
  exact ⟨ea, width, preState, rnUnk, rtUnk, hsite', by simp [stlxrMonitorReadback, hsite'],
    hw, he, hm, htr, hrec⟩

/-- Direct `__DecodeA64` CU overlap no-attempt theorem for `STXR`. -/
theorem stxr_decode_cu_noAttempt (real : Type) [SailReal real]
    (x : STXR.Fields) (pc : Int) (s : State)
    (hready : UserReady STXR.form s)
    (hb : featureAt s.regs .FEAT_BTI = false ∨ btiFault s = false)
    (hcu : cuStepEval 1193 (x.Rs.toNat == x.Rt.toNat) { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } = none ∨
      ∃ rt_u s1,
        cuStepEval 1193 (x.Rs.toNat == x.Rt.toNat) { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } = some (rt_u, s1) ∧
        cuStepEval 1190 ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) s1 = none) :
    stxrMonitorReadback x s = none ∧
    stxrObservedTraceOf x s = [] ∧
    ∃ e u, (__DecodeA64 (real := real) pc (STXR.encode x) : SailM Unit) s = .error e u ∧ u.events = s.events := by
  rw [stxr_decode_eq real x pc s hready]
  have hb' : featureAt s.regs .FEAT_BTI = false ∨
      btiFault { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } = false := by
    rwa [btiFault_setSEE]
  obtain ⟨hsite, htr, herr⟩ := exclStoreCUProg_cu_noAttempt (featureAt s.regs .FEAT_BTI) false
    (STXR.dsz x) x.Rn x.Rs x.Rt { s with regs := Register.SEE.set STXR.form.seeIndex s.regs } hb' hcu
  have hsite' : stxrMonitorSiteOf x s = none := hsite
  exact ⟨by simp [stxrMonitorReadback, hsite'], htr, herr⟩

/-- Direct `__DecodeA64` CU overlap no-attempt theorem for `STLXR`. -/
theorem stlxr_decode_cu_noAttempt (real : Type) [SailReal real]
    (x : STLXR.Fields) (pc : Int) (s : State)
    (hready : UserReady STLXR.form s)
    (hb : featureAt s.regs .FEAT_BTI = false ∨ btiFault s = false)
    (hcu : cuStepEval 1193 (x.Rs.toNat == x.Rt.toNat) { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } = none ∨
      ∃ rt_u s1,
        cuStepEval 1193 (x.Rs.toNat == x.Rt.toNat) { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } = some (rt_u, s1) ∧
        cuStepEval 1190 ((x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)) s1 = none) :
    stlxrMonitorReadback x s = none ∧
    stlxrObservedTraceOf x s = [] ∧
    ∃ e u, (__DecodeA64 (real := real) pc (STLXR.encode x) : SailM Unit) s = .error e u ∧ u.events = s.events := by
  rw [stlxr_decode_eq real x pc s hready]
  have hb' : featureAt s.regs .FEAT_BTI = false ∨
      btiFault { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } = false := by
    rwa [btiFault_setSEE]
  obtain ⟨hsite, htr, herr⟩ := exclStoreCUProg_cu_noAttempt (featureAt s.regs .FEAT_BTI) true
    (STLXR.dsz x) x.Rn x.Rs x.Rt { s with regs := Register.SEE.set STLXR.form.seeIndex s.regs } hb' hcu
  have hsite' : stlxrMonitorSiteOf x s = none := hsite
  exact ⟨by simp [stlxrMonitorReadback, hsite'], htr, herr⟩


end IsaWitness.Std.Leak
