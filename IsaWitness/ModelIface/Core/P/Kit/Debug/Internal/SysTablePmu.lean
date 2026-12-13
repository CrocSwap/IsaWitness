/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Debug.Defs.SysTablePmu
import IsaWitness.ModelIface.Core.P.Kit.Debug.Defs.SysTablePmu
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.Base.Interface.Readiness

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
/-!
# Shared PMU query prefix in the MSR wrapper

The model evaluates this query even when the selected register is outside the PMU bank.
The counter count comes from IMPDEF; the accessible count is bounded even on the constrained draw
branch.
-/
-- CORE: preserve the exact occurrence state while proving the range guarantee of the finite oracle
-- draw.
namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

private theorem pmuNum_run (s : State) : GetNumEventCounters () s = .ok (pmuNum s.regs) s := rfl

private theorem pmuRange (n : Int) (hn : 0 ≤ n) (s : State) :
    ∃ v, ConstrainUnpredictableInteger 0 n .Unpredictable_PMUEVENTCOUNTER s =
      .ok v (skipState [496, 499] s) ∧ 0 ≤ v.2 ∧ v.2 ≤ n := by
  have hn' : (0 ≤b n) = true := by simp [hn]
  simp only [ConstrainUnpredictableInteger, hn', ArmFull.assert, PreSail.assert,
    bind, EStateM.bind, pure, EStateM.pure, occLabel_run, undefined_Constraint,
    undefined_range_at, PreSail.undefined_range_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, skipState, List.foldl]
  have hkind : ((.Unpredictable_PMUEVENTCOUNTER : Unpredictable) == .Unpredictable_BPNOTIMPL) =
      false := by decide
  have hother : ((.Unpredictable_PMUEVENTCOUNTER : Unpredictable) == .Unpredictable_BPNOTCTXCMP ||
      ((.Unpredictable_PMUEVENTCOUNTER : Unpredictable) == .Unpredictable_RESBPMASK ||
        (.Unpredictable_PMUEVENTCOUNTER : Unpredictable) == .Unpredictable_RESWPMASK)) = false := by
            decide
  simp only [ite_true, hkind, hother, hn, Bool.false_eq_true, ↓reduceIte, EStateM.pure,
    PreSail.internal_pick_at, internal_pick_at, PreSail.chooseAt, Bind.bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Int.sub_zero, Int.zero_add]
  refine ⟨_, rfl, Int.natCast_nonneg _, ?_⟩
  let i := oracleChoiceSource.chooseAt (.fin (n - 0).toNat) (nextLabel 499 (bumpState 496 s))
    (bumpState 499 (bumpState 496 s)).choiceState
  change (i.val : Int) ≤ n
  have hi := i.isLt
  change i.val < (n - 0).toNat + 1 at hi
  omega

theorem pmuAccessible (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hn : PmuCountersWellFormed s.regs) :
    ∃ n, AArch64_GetNumEventCountersAccessible () s = .ok n (skipState (pmuAccessibleSites s.regs)
        s) ∧
      0 ≤ n ∧ n ≤ 31 := by
  let u := bumpState 501 s
  have he : EL2Enabled () u = .ok (el2At s.regs) (skipState (el2Sites s.regs) u) :=
    el2Query_run u h32 h64
  have hp : (Register.PSTATE.get u.regs).EL = EL0 := hel
  have hn0 : 0 ≤ pmuNum s.regs := hn.1
  have hn31 : pmuNum s.regs ≤ 31 := hn.2
  simp only [AArch64_GetNumEventCountersAccessible,
    Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pmuNum_run,
    PreSail.readReg_apply]
  dsimp only [u] at hp he
  simp only [EStateM.bind, PreSail.readReg_apply, hp, show (EL0 == EL1) = false by decide,
    beq_self_eq_true, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, EStateM.pure, he]
  cases heAt : el2At s.regs with
  | false =>
    refine ⟨pmuNum s.regs, ?_, hn0, hn31⟩
    simp [heAt, pmuAccessibleSites, pmuConstrained, EStateM.pure, skipState, List.foldl_append,
      show (bumpState 501 s).regs = s.regs from rfl]
  | true =>
    let v := skipState (el2Sites s.regs) (bumpState 501 s)
    have hv : v.regs = s.regs := skipState_regs _ _
    simp only [heAt, Bool.true_eq, ↓reduceIte, EStateM.bind, PreSail.readReg_apply, HaveFeatHPMN0,
      feature_run, EStateM.pure, skipState_regs, show (bumpState 501 s).regs = s.regs from rfl]
    have hfeature : IsFeatureImplemented .FEAT_HPMN0 v = .ok (featureAt s.regs .FEAT_HPMN0) v := by
      rw [feature_run, hv]
    have hcond : (if (pmuHpmn s.regs >b pmuNum s.regs) then EStateM.pure true else
        EStateM.bind (IsFeatureImplemented .FEAT_HPMN0) (fun f =>
          EStateM.bind (EStateM.pure (!f)) (fun nf =>
            EStateM.pure (nf && pmuHpmn s.regs == 0))) : SailM Bool) v =
        .ok (pmuConstrained s.regs) v := by
      cases hab : (pmuHpmn s.regs >b pmuNum s.regs) <;>
        simp [pmuConstrained, heAt, hab, EStateM.bind, hfeature, EStateM.pure]
    dsimp only [pmuHpmn, v] at hcond
    erw [hcond]
    cases hc : pmuConstrained s.regs with
    | false =>
      have hnLe : pmuHpmn s.regs ≤ pmuNum s.regs := by
        have hd : (pmuHpmn s.regs >b pmuNum s.regs) = false := by
          have hcl : ((pmuHpmn s.regs >b pmuNum s.regs) ||
              (!featureAt s.regs .FEAT_HPMN0 && pmuHpmn s.regs == 0)) = false := by
            simpa only [pmuConstrained, heAt, Bool.true_and] using hc
          exact (Bool.or_eq_false_iff.mp hcl).1
        have hnlt : ¬ pmuNum s.regs < pmuHpmn s.regs := of_decide_eq_false hd
        omega
      have hnNonneg : 0 ≤ pmuHpmn s.regs := Int.natCast_nonneg _
      refine ⟨pmuHpmn s.regs, ?_, hnNonneg, Int.le_trans hnLe hn31⟩
      simp [v, pmuAccessibleSites, hc, skipState, List.foldl_append, pure, EStateM.pure]
      rfl
    | true =>
      obtain ⟨x, hx, hlo, hhi⟩ := pmuRange (pmuNum s.regs) hn0 v
      refine ⟨x.2, ?_, hlo, Int.le_trans hhi hn31⟩
      simp only [Bool.true_eq, ite_true, EStateM.bind]
      dsimp only [v] at hx
      erw [hx]
      simp [v, pmuAccessibleSites, hc, skipState, List.foldl_append, pure, EStateM.pure]

theorem pmuMask_run (s : State) (hel : s.regs.PSTATE.EL = EL0)
    (nrw : s.regs.PSTATE.nRW = 0#1)
    (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) (hn : PmuCountersWellFormed s.regs) :
    ∃ mask, PMUCounterMask () s = .ok mask (skipState (pmuMaskSites s.regs) s) := by
  let u := bumpState 502 s
  obtain ⟨n, hx, lo, hi⟩ := pmuAccessible u hel h32 h64 hn
  have ha : UsingAArch32 () u = .ok false u := usingAArch32_run u nrw h64
  dsimp only [u] at ha hx
  have hlo : (n ≥b 0) = true := by simp [lo]
  have hhi : (64 ≥b n) = true := by
    have h : n ≤ 64 := by omega
    simp [h]
  simp only [PMUCounterMask, Bind.bind, EStateM.bind, pure, EStateM.pure, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
    ha, Bool.false_eq_true, ↓reduceIte, hx, hlo, hhi, ArmFull.assert, PreSail.assert,
    HaveAArch64, HavePMUv3ICNTR, feature_run, skipState_regs, show (bumpState 502 s).regs = s.regs
        from rfl,
    h64, Bool.true_eq, ite_true, pmuMaskSites]
  exact ⟨_, rfl⟩



end
end IsaWitness.Std.SysTable
