/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.SeeRetryDecode
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Step.Shims

public noncomputable section

/-! (D1009) `MemPremises` preservation under `Register.SEE` + `bumpsState`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Step.SeeRetryMem

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

private theorem security0State_regs (t : State) : (Mem.security0State t).regs = t.regs := by
  unfold Mem.security0State
  dsimp only
  cases featureAt t.regs .FEAT_RME
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (!IsaWitness.Std.Regime.haveEL t.regs EL3)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hMF.Model_Regime.elUsing_regs EL3 (bumpState 503 t)
    · rfl
  · rfl

private theorem elIsInHost0_fst_eq (u v : State)
    (h32u : IsaWitness.Std.Regime.noAArch32Above u.regs)
    (h32v : IsaWitness.Std.Regime.noAArch32Above v.regs)
    (hF : u.regs.FeatureImpl = v.regs.FeatureImpl)
    (h64 : u.regs.bank_BitVec_64 = v.regs.bank_BitVec_64)
    (h32b : u.regs.bank_BitVec_32 = v.regs.bank_BitVec_32) :
    (IsaWitness.Std.Regime.elIsInHost0 u).1 = (IsaWitness.Std.Regime.elIsInHost0 v).1 := by
  have hu2 : (IsaWitness.Std.Regime.elUsing EL2 u).1 = false :=
    hMF.Model_Regime.elUsing_false EL2 u h32u (by decide)
  have hv2 : (IsaWitness.Std.Regime.elUsing EL2 v).1 = false :=
    hMF.Model_Regime.elUsing_false EL2 v h32v (by decide)
  have hu1r : (IsaWitness.Std.Regime.elUsing EL2 u).2.regs = u.regs :=
    hMF.Model_Regime.elUsing_regs EL2 u
  have hv1r : (IsaWitness.Std.Regime.elUsing EL2 v).2.regs = v.regs :=
    hMF.Model_Regime.elUsing_regs EL2 v
  have hhe : ∀ el, IsaWitness.Std.Regime.haveEL u.regs el =
      IsaWitness.Std.Regime.haveEL v.regs el := fun el => by
    unfold IsaWitness.Std.Regime.haveEL; simp only [featureAt, hF]
  have hscr : IsaWitness.Std.Regime.scrGen u.regs = IsaWitness.Std.Regime.scrGen v.regs := by
    unfold IsaWitness.Std.Regime.scrGen IsaWitness.Std.Regime.haveAArch64
    simp only [Register.SCR_EL3, Register.SCR, Regs.ref_BitVec_64, Regs.ref_BitVec_32,
      featureAt, hF, h64, h32b]
    rfl
  have hse2 : ∀ (a b : State), a.regs = u.regs → b.regs = v.regs →
      (IsaWitness.Std.Regime.isSecureEL2Enabled a).1 =
        (IsaWitness.Std.Regime.isSecureEL2Enabled b).1 := by
    intro a b ha hb
    have ha32 : IsaWitness.Std.Regime.noAArch32Above a.regs := ha.symm ▸ h32u
    have hb32 : IsaWitness.Std.Regime.noAArch32Above b.regs := hb.symm ▸ h32v
    have ha3 := hMF.Model_Regime.elUsing_false EL3 a ha32 (by decide)
    have hb3 := hMF.Model_Regime.elUsing_false EL3 b hb32 (by decide)
    unfold IsaWitness.Std.Regime.isSecureEL2Enabled
    rw [ha, hb, hhe EL2, hhe EL3,
      show featureAt u.regs .FEAT_SEL2 = featureAt v.regs .FEAT_SEL2 by simp [featureAt, hF]]
    cases (IsaWitness.Std.Regime.haveEL v.regs EL2 && featureAt v.regs .FEAT_SEL2)
    · rfl
    · simp only [↓reduceIte]
      cases IsaWitness.Std.Regime.haveEL v.regs EL3
      · rfl
      · simp only [↓reduceIte]
        rw [ha3, hb3]
        simp only [Register.SCR_EL3, Regs.ref_BitVec_64, h64]
  have he2 : ∀ (a b : State), a.regs = u.regs → b.regs = v.regs →
      (IsaWitness.Std.Regime.el2Enabled a).1 = (IsaWitness.Std.Regime.el2Enabled b).1 := by
    intro a b ha hb
    unfold IsaWitness.Std.Regime.el2Enabled
    rw [ha, hb, hhe EL2, hhe EL3, hscr]
    cases IsaWitness.Std.Regime.haveEL v.regs EL2
    · rfl
    · simp only [↓reduceIte]
      cases IsaWitness.Std.Regime.haveEL v.regs EL3
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases (_get_SCRType_NS (IsaWitness.Std.Regime.scrGen v.regs) == 1#1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hse2 (bumpState 490 a) (bumpState 490 b) ha hb
        · rfl
  unfold IsaWitness.Std.Regime.elIsInHost0
  rw [show featureAt u.regs .FEAT_VHE = featureAt v.regs .FEAT_VHE by simp [featureAt, hF]]
  cases featureAt v.regs .FEAT_VHE
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hu2, hv2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [he2 _ _ hu1r hv1r]
    cases (IsaWitness.Std.Regime.el2Enabled (IsaWitness.Std.Regime.elUsing EL2 v).2).1
    · rfl
    · simp only [↓reduceIte, Register.HCR_EL2, Regs.ref_BitVec_64, h64]

private theorem translationRegime_el0_runVal (t : State)
    (hel0 : t.regs.PSTATE.EL = 0#2) (h32 : IsaWitness.Std.Regime.noAArch32Above t.regs)
    (hsec : SecurityEncodingValid t.regs) :
    Translate.runVal (TranslationRegime EL0) t =
      some (if (IsaWitness.Std.Regime.elIsInHost0 t).1 then .Regime_EL20 else .Regime_EL10) := by
  have hcur : CurrentSecurityState () t = .ok (Mem.security0 t.regs) (Mem.security0State t) := by
    unfold CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hel0]
    exact hMF.Kit_Memory_Internal_Security.securityStateAtEL0_run t h32 hsec
  have hsecRegs : (Mem.security0State t).regs = t.regs := security0State_regs t
  have h32s : IsaWitness.Std.Regime.noAArch32Above (Mem.security0State t).regs := by
    rw [hsecRegs]; exact h32
  unfold Translate.runVal TranslationRegime
  simp only [EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    bind, EStateM.bind, pure, EStateM.pure, hcur]
  by_cases hss : (Mem.security0 t.regs == SecurityState.SS_Secure) = true
  · simp only [hss, ↓reduceIte]
    have hEl3 : (3#2 : BitVec 2) = EL3 := rfl
    rw [hEl3, hMF.Model_Regime.elUsing_run EL3 (Mem.security0State t) (by decide),
        hMF.Model_Regime.elUsing_false EL3 (Mem.security0State t) h32s (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure,
      show (0#2 : BitVec 2) = EL0 from rfl, hMF.Model_Regime.elIsInHost0_run]
    have hr2 : (IsaWitness.Std.Regime.elUsing EL3 (Mem.security0State t)).2.regs = t.regs := by
      rw [hMF.Model_Regime.elUsing_regs, hsecRegs]
    have h32r2 : IsaWitness.Std.Regime.noAArch32Above
        (IsaWitness.Std.Regime.elUsing EL3 (Mem.security0State t)).2.regs := by rw [hr2]; exact h32
    rw [elIsInHost0_fst_eq _ t h32r2 h32
        (congrArg Regs.FeatureImpl hr2) (congrArg Regs.bank_BitVec_64 hr2)
        (congrArg Regs.bank_BitVec_32 hr2)]
  · simp only [hss, ↓reduceIte, Bool.false_eq_true, EStateM.bind, EStateM.pure,
      show (0#2 : BitVec 2) = EL0 from rfl, hMF.Model_Regime.elIsInHost0_run]
    rw [elIsInHost0_fst_eq _ t h32s h32 (congrArg Regs.FeatureImpl hsecRegs)
        (congrArg Regs.bank_BitVec_64 hsecRegs) (congrArg Regs.bank_BitVec_32 hsecRegs)]

theorem memPremises_seeSet_pf (s : State) (k : Int) (ks : List Nat)
    (hel0 : s.regs.PSTATE.EL = 0#2) (h32 : IsaWitness.Std.Regime.noAArch32Above s.regs)
    (hsec : SecurityEncodingValid s.regs) (hM : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (BtiStep.bumpsState ks { s with regs := Register.SEE.set k s.regs }) := by
  let s1 : State := { s with regs := Register.SEE.set k s.regs }
  let s2 : State := BtiStep.bumpsState ks s1
  have hregs : s2.regs = s1.regs := hMF.Model_BtiStep.bumpsState_regs ks s1
  have hP : s2.regs.PSTATE = s.regs.PSTATE := by rw [hregs]; rfl
  have hF : s2.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hregs]; rfl
  have h64_2 : s2.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by rw [hregs]; rfl
  have h32b_2 : s2.regs.bank_BitVec_32 = s.regs.bank_BitVec_32 := by rw [hregs]; rfl
  have hel0_2 : s2.regs.PSTATE.EL = 0#2 := by rw [hP]; exact hel0
  have h32_2 : IsaWitness.Std.Regime.noAArch32Above s2.regs := by
    unfold IsaWitness.Std.Regime.noAArch32Above featureAt at h32 ⊢; rw [hF]; exact h32
  have hsec_2 : SecurityEncodingValid s2.regs := by
    unfold SecurityEncodingValid effectiveSCR_EL3_NS rmeEL3 at hsec ⊢
    simp only [Register.SCR_EL3, Regs.ref_BitVec_64, featureAt, hF, h64_2]
    exact hsec
  have hhostEq : (IsaWitness.Std.Regime.elIsInHost0 s2).1 =
      (IsaWitness.Std.Regime.elIsInHost0 s).1 := elIsInHost0_fst_eq s2 s h32_2 h32 hF h64_2 h32b_2
  have hv1 : ∀ b : Bool, Translate.isV1Regime (if b then .Regime_EL20 else .Regime_EL10) = true :=
    fun b => by cases b <;> rfl
  have hA1 := hMH.alignmentEnforced_of_regime hel0 h32 (hv1 _)
    (translationRegime_el0_runVal s hel0 h32 hsec)
  have hA2 := hMH.alignmentEnforced_of_regime hel0_2 h32_2 (hv1 _)
    (translationRegime_el0_runVal s2 hel0_2 h32_2 hsec_2)
  have hAlign : Translate.runVal (AlignmentEnforced ()) s2 = some false := by
    rw [hA2, hhostEq]
    simp only [Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, h64_2]
    exact hA1.symm.trans hM.noAlignCheck
  exact ⟨by unfold featureAt; rw [hF]; exact hM.lse2,
         by unfold featureAt; rw [hF]; exact hM.noMTE2, hAlign⟩

end IsaWitness.ModelIface.Step.SeeRetryMem
