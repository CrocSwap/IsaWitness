/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Choice.Internal.SelectorBounds

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Census

private theorem currentSecurityAtEL0 (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (a64Above : noAArch32Above s.regs) (encoding : SecurityEncodingValid s.regs) :
    CurrentSecurityState () s =
      .ok (Mem.security0 s.regs) (skipState (Mem.security0Sites s.regs) s) := by
  unfold CurrentSecurityState
  exact Mem.securityStateAtEL_run' _ el0 s a64Above encoding

private theorem translationRegime_el0_cases (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (a64Above : noAArch32Above s.regs) (encoding : SecurityEncodingValid s.regs) :
    Runs (TranslationRegime EL0) s (fun regime t =>
      (regime = .Regime_EL10 ∨ regime = .Regime_EL20) ∧ t.regs = s.regs) := by
  unfold TranslationRegime
  simp only [show (EL0 == EL3) = false from rfl, show (EL0 == EL2) = false from rfl,
    show (EL0 == EL1) = false from rfl, show (EL0 == EL0) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.bind ⟨_, _, currentSecurityAtEL0 s el0 a64Above encoding, ?_⟩)
  let base := skipState (Mem.security0Sites s.regs) s
  have regs : base.regs = s.regs := skipState_regs _ _
  by_cases secure : (Mem.security0 s.regs == .SS_Secure) = true
  · simp only [pure_bind, secure, ↓reduceIte]
    have sourceEq : ELUsingAArch32 EL3 base = .ok false (elUsing EL3 base).2 := by
      rw [elUsing_run EL3 base (by decide), elUsing_false EL3 base (regs ▸ a64Above) (by decide)]
    refine ⟨false, _, sourceEq, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind ⟨_, _, elIsInHost0_run _, ?_⟩
    refine Runs.pure ⟨?_, (elIsInHost0_regs _).trans ((elUsing_regs _ _).trans regs)⟩
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · simp only [secure, ↓reduceIte, pure_bind, Bool.false_eq_true]
    refine ⟨false, base, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind ⟨_, _, elIsInHost0_run _, ?_⟩
    refine Runs.pure ⟨?_, (elIsInHost0_regs _).trans regs⟩
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem effectiveTcfMode (mode : BitVec 2) (s : State) :
    Runs (do
      if mode == 3#2 then
        let asymmetric ← HaveMTEAsymFaultExt ()
        if !asymmetric then
          let (_, value) ← ConstrainUnpredictableBits .Unpredictable_RESTCF 2
          pure value
        else pure mode
      else pure mode) s (fun _ _ => True) := by
  split
  · refine Runs.bind ⟨_, _, show HaveMTEAsymFaultExt () s =
      .ok (featureAt s.regs .FEAT_MTE4) s by rw [HaveMTEAsymFaultExt, feature_run], ?_⟩
    cases flag : featureAt s.regs .FEAT_MTE4
    · simp only [Bool.not_false, ↓reduceIte]
      exact Runs.bind ((restcf_selector_runs s).mono fun value _ _ => by
        cases value
        exact Runs.pure trivial)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact Runs.pure trivial
  · exact Runs.pure trivial

private theorem elIsInHost2_returns (s : State) :
    Runs (ELIsInHost EL2) s (fun _ _ => True) := by
  unfold ELIsInHost
  simp only [show (EL2 == EL3) = false from rfl, show (EL2 == EL2) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, HaveVirtHostExt]
  refine Runs.bind (Runs.bind ⟨_, s, feature_run .FEAT_VHE s, ?_⟩)
  cases hf : featureAt s.regs .FEAT_VHE
  · simp only [Bool.not_false, ↓reduceIte, pure_bind]
    exact ⟨true, s, rfl, Runs.pure trivial⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
    obtain ⟨w, t, eq⟩ : ∃ w t, ELUsingAArch32 EL2 s = .ok w t :=
      ⟨_, _, elUsing_run EL2 s (by decide)⟩
    refine ⟨w, t, eq, ?_⟩
    cases w
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind ⟨_, _, el2Enabled_run t, ?_⟩
      cases enabled : (el2Enabled t).1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Runs.pure trivial
      · simp only [↓reduceIte]
        exact Runs.bind ⟨_, (el2Enabled t).2, rfl, Runs.pure trivial⟩
    · exact Runs.pure trivial

private theorem tcfRegime_cases (s : State) (el : BitVec 2) (el0 : s.regs.PSTATE.EL = EL0)
    (a64Above : noAArch32Above s.regs) (encoding : SecurityEncodingValid s.regs) :
    Runs (TranslationRegime el) s (fun r _ =>
      r = .Regime_EL10 ∨ r = .Regime_EL20 ∨ r = .Regime_EL2 ∨ r = .Regime_EL3) := by
  have levels : el = EL0 ∨ el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    have bound := el.isLt
    simp only [← BitVec.toNat_inj, EL0, EL1, EL2, EL3, BitVec.toNat_ofNat, Nat.reducePow,
        Nat.reduceMod]
    omega
  rcases levels with rfl | rfl | rfl | rfl
  · exact (translationRegime_el0_cases s el0 a64Above encoding).mono fun _ _ h =>
      h.1.elim Or.inl (fun h20 => Or.inr (Or.inl h20))
  · exact ⟨_, s, rfl, Or.inl rfl⟩
  · change Runs (do
      let host ← ELIsInHost EL2
      pure (if host then .Regime_EL20 else .Regime_EL2 : ArmFull.Regime)) s _
    exact Runs.bind ((elIsInHost2_returns s).mono fun host _ _ => by
      cases host
      · exact Runs.pure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Runs.pure (Or.inr (Or.inl rfl)))
  · change Runs (do
      let a32 ← ELUsingAArch32 EL3
      pure (if a32 then .Regime_EL30 else .Regime_EL3 : ArmFull.Regime)) s _
    have execution : ELUsingAArch32 EL3 s = .ok false (elUsing EL3 s).2 := by
      rw [elUsing_run EL3 s (by decide), elUsing_false EL3 s a64Above (by decide)]
    exact Runs.bind ⟨false, _, execution, Runs.pure (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- At an EL0 AArch64 execution cut, the tag-check mode query selects a valid regime. The
constrained
selector succeeds even for the reserved encoding with asymmetric MTE off. -/
theorem effectiveTCF_runs (s : State) (el : BitVec 2) (el0 : s.regs.PSTATE.EL = EL0)
    (a64Above : noAArch32Above s.regs) (encoding : SecurityEncodingValid s.regs) :
    Runs (AArch64_EffectiveTCF el) s (fun _ _ => True) := by
  unfold AArch64_EffectiveTCF
  refine Runs.bind (Runs.bind (Runs.occLabel 1358 fun label base frame => ?_))
  refine ⟨_, base, rfl, ?_⟩
  have ex : base.regs.PSTATE.EL = EL0 := frame.1 ▸ el0
  have above : noAArch32Above base.regs := frame.1 ▸ a64Above
  have enc : SecurityEncodingValid base.regs := frame.1 ▸ encoding
  obtain ⟨regime, t, sourceEq, post⟩ := tcfRegime_cases base el ex above enc
  refine Runs.bind ⟨regime, t, sourceEq, ?_⟩
  rcases post with rfl | rfl | rfl | rfl
  · cases (el == EL0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;>
      exact Runs.bind ⟨_, t, rfl, effectiveTcfMode _ _⟩
  · cases (el == EL0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;>
      exact Runs.bind ⟨_, t, rfl, effectiveTcfMode _ _⟩
  · simp only [bind_assoc, pure_bind]
    exact Runs.bind ⟨_, t, rfl, effectiveTcfMode _ _⟩
  · simp only [bind_assoc, pure_bind]
    exact Runs.bind ⟨_, t, rfl, effectiveTcfMode _ _⟩


end IsaWitness.Std.Census
