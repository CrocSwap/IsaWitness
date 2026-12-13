/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Regime
import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.P.Model.EndOfDecode

@[expose] public section

/-!
# Exception-level, security and translation-regime queries at EL0

Total transcriptions of the model's `HaveEL`, `HaveAArch64`, `HaveAArch32EL`, `SCR_GEN_read`,
`IsSecureBelowEL3`,
`ELStateUsingAArch32K` / `ELUsingAArch32`, `IsSecureEL2Enabled`, `EL2Enabled`, `ELIsInHost EL0`,
`S1TranslationRegime EL0`, `EffectiveTBI _ _ EL0`, `AddrTop _ _ EL0` and `AArch64_BranchAddr _ EL0`
as functions of
the state, each with a run lemma (`X s = .ok (f s).1 (f s).2`). Draw sites a path takes appear as
`bumpState` in the
result state; a draw whose value is used (`drawBool`, `drawBit1`) reads the oracle at that site.
Every function leaves
the registers unchanged (`_regs` lemmas). The assertions on these paths (an AArch32 translation
regime) are
discharged by `UserReady.noAArch32Above` (`addrTopOk_of_ready`); `addrTopOk_rw` gives the same from
SCR_EL3.RW = HCR_EL2.RW = 1.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.Regime
noncomputable section

/-- `bind_ok` for a first action that may move the state. -/
theorem bind_okS {α β : Type} {x : SailM α} {k : α → SailM β} {s s' : State} {a : α} (hx : x s = .ok
    a s') :
    (x >>= k) s = k a s' := by
  show EStateM.bind x k s = _
  simp only [EStateM.bind, hx]

theorem bump_regs (n : Nat) (s : State) : (bumpState n s).regs = s.regs := rfl

theorem haveEL_run (el : BitVec 2) (s : State) : HaveEL el s = .ok (haveEL s.regs el) s := by
  unfold HaveEL haveEL
  by_cases h1 : (el == EL0 || el == EL1) = true
  · simp only [h1, ↓reduceIte, pure, EStateM.pure]
  · by_cases h2 : (el == EL2) = true
    · cases a : featureAt s.regs .FEAT_AA64EL2 <;> cases b : featureAt s.regs .FEAT_AA32EL2 <;>
        simp [h1, h2, bind, EStateM.bind, feature_run, pure, EStateM.pure, a, b]
    · cases a : featureAt s.regs .FEAT_AA64EL3 <;> cases b : featureAt s.regs .FEAT_AA32EL3 <;>
        simp [h1, h2, bind, EStateM.bind, feature_run, pure, EStateM.pure, a, b]

theorem haveAArch64_run (s : State) : HaveAArch64 () s = .ok (haveAArch64 s.regs) s := by
  unfold HaveAArch64 haveAArch64
  cases h0 : featureAt s.regs .FEAT_AA64EL0 <;> cases h1 : featureAt s.regs .FEAT_AA64EL1 <;>
    cases h2 : featureAt s.regs .FEAT_AA64EL2 <;> cases h3 : featureAt s.regs .FEAT_AA64EL3 <;>
    simp [bind, EStateM.bind, feature_run, pure, EStateM.pure, h0, h1, h2, h3]

theorem haveAArch32EL_run (el : BitVec 2) (s : State) : HaveAArch32EL el s = .ok (haveAArch32EL
    s.regs el) s := by
  unfold HaveAArch32EL haveAArch32EL
  by_cases h0 : (el == EL0) = true <;> by_cases h1 : (el == EL1) = true <;> by_cases h2 : (el ==
      EL2) = true <;>
    simp only [h0, h1, h2, ↓reduceIte, Bool.false_eq_true, feature_run]

theorem scrGen_run (s : State) (h3 : haveEL s.regs EL3 = true) :
    SCR_GEN_read () s = .ok (scrGen s.regs) (bumpState 490 s) := by
  unfold SCR_GEN_read scrGen
  refine (bind_okS (haveEL_run EL3 s)).trans ?_
  rw [h3]
  refine (bind_okS (s' := s) (a := ()) (by
      simp [ArmFull.assert, PreSail.assert, pure, EStateM.pure])).trans ?_
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, haveAArch64_run, bump_regs]
  cases h : haveAArch64 s.regs <;>
    simp [h, PreSail.readReg_apply, bind, EStateM.bind, pure, EStateM.pure, bump_regs]

theorem secureOnly_run (s : State) : ImpDefBool "Secure-only implementation" s = .ok true s := by
  unfold ImpDefBool; simp (config := {decide := true}) only [↓reduceIte, Bool.false_eq_true]; rfl

theorem isSecureBelowEL3_run (s : State) :
    IsSecureBelowEL3 () s = .ok (isSecureBelowEL3 s).1 (isSecureBelowEL3 s).2 := by
  unfold IsSecureBelowEL3 isSecureBelowEL3
  refine (bind_okS (haveEL_run EL3 s)).trans ?_
  cases h3 : haveEL s.regs EL3
  · simp only [Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, haveEL_run, HaveSecureEL2Ext,
      feature_run,
      haveAArch64_run, pure, EStateM.pure]
    cases h2 : haveEL s.regs EL2 <;> cases hs : featureAt s.regs .FEAT_SEL2 <;> cases ha :
        haveAArch64 s.regs <;>
      simp [h2, hs, ha, __IMPDEF_boolean, secureOnly_run, bind, EStateM.bind, pure, EStateM.pure,
          haveEL_run,
        HaveSecureEL2Ext, feature_run, haveAArch64_run]
  · simp only [↓reduceIte, bind, EStateM.bind, scrGen_run s h3, pure, EStateM.pure]

theorem unknownBool_run (s : State) : __UNKNOWN_boolean () s = .ok (drawBool 8 s) (bumpState 8 s) :=
    by rfl

theorem bit1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  rcases b with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp [BitVec.ofNat]

theorem bit2_cases (b : BitVec 2) : b = 0#2 ∨ b = 1#2 ∨ b = 2#2 ∨ b = 3#2 := by
  rcases b with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [BitVec.ofNat]

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) (s s' : State) :
    (if c then (EStateM.Result.ok a s : EStateM.Result (Error exception) State α) else .ok b s') =
      .ok (if c then a else b) (if c then s else s') := by
  split <;> rfl

theorem pure_apply {α : Type} (x : α) (s : State) : (pure x : SailM α) s = .ok x s := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem elK_run (el : BitVec 2) (secure : Bool) (s : State) :
    ELStateUsingAArch32K el secure s = .ok (elK el secure s).1 (elK el secure s).2 := by
  unfold ELStateUsingAArch32K
  refine (bind_okS (haveAArch32EL_run el s)).trans ?_
  simp only [sail_ite_apply, pure_apply]
  cases h32 : haveAArch32EL s.regs el
  · simp [elK, h32]
  cases hse : (secure && el == EL2)
  · refine (bind_okS (haveAArch64_run s)).trans ?_
    simp only [sail_ite_apply, pure_apply]
    cases h64 : haveAArch64 s.regs
    · simp [elK, h32, hse, h64]
    refine (bind_okS (unknownBool_run s)).trans ?_
    simp only [bind, EStateM.bind, sail_ite_apply, pure_apply, haveEL_run, HaveSecureEL2Ext,
        HaveVirtHostExt,
      feature_run, PreSail.readReg_apply, bump_regs, unknownBool_run, Register.PSTATE_get]
    cases h3 : haveEL s.regs EL3 <;> cases h2 : haveEL s.regs EL2 <;> cases hsel : featureAt s.regs
        .FEAT_SEL2 <;>
      cases hv : featureAt s.regs .FEAT_VHE <;> cases secure <;>
      simp [elK, h32, hse, h64, h3, h2, hsel, hv, bump_regs, ite_ok] <;>
      by_cases he : el = EL0 <;> by_cases hp : s.regs.PSTATE.EL = EL0 <;>
      simp_all [unknownBool_run, pure_apply, bump_regs, ite_ok] <;>
      (repeat' split) <;> (try simp_all) <;>
      (generalize _get_SCR_EL3_Type_EEL2 (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = a1 at *
       generalize _get_SCR_EL3_Type_RW (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = a2 at *
       generalize _get_HCR_EL2_Type_RW (s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) = a3 at *
       generalize (_get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2) +++
         _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2)) = a4 at *
       rcases bit1_cases a1 with rfl | rfl <;> rcases bit1_cases a2 with rfl | rfl <;>
         rcases bit1_cases a3 with rfl | rfl <;> rcases bit2_cases a4 with rfl | rfl | rfl | rfl <;>
         rcases bit2_cases el with
             rfl | rfl | rfl | rfl <;> (try rfl) <;> simp_all (config := {decide := true}))
  · simp [elK, h32, hse]

theorem elK_known (el : BitVec 2) (secure : Bool) (s : State) (h : el ≠ EL0) : (elK el secure s).1.1
    = true := by
  have : (el == EL0) = false := by simpa using h
  unfold elK; dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  simp [this]

theorem elState_run (el : BitVec 2) (secure : Bool) (s : State) (h : el ≠ EL0) :
    ELStateUsingAArch32 el secure s =
      .ok (elK el secure (bumpState 488 (bumpState 487 s))).1.2 (elK el secure (bumpState 488
          (bumpState 487 s))).2 := by
  unfold ELStateUsingAArch32
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt, get,
      getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, elK_run, pure_apply]
  have hk := elK_known el secure (bumpState 488 (bumpState 487 s)) h
  simp only [ArmFull.assert, PreSail.assert, sail_ite_apply, hk, ↓reduceIte, pure_apply]

theorem elUsing_run (el : BitVec 2) (s : State) (h : el ≠ EL0) :
    ELUsingAArch32 el s = .ok (elUsing el s).1 (elUsing el s).2 := by
  unfold ELUsingAArch32 elUsing
  refine (bind_okS (isSecureBelowEL3_run s)).trans ?_
  exact elState_run el _ _ h

theorem el3_ne : EL3 ≠ EL0 := by decide
theorem el2_ne : EL2 ≠ EL0 := by decide

theorem elK_regs (el : BitVec 2) (sec : Bool) (s : State) : (elK el sec s).2.regs = s.regs := by
  unfold elK; dsimp only; repeat' split <;> try rfl

theorem isSecureBelowEL3_regs (s : State) : (isSecureBelowEL3 s).2.regs = s.regs := by
  unfold isSecureBelowEL3; repeat' split <;> try rfl

theorem elUsing_regs (el : BitVec 2) (s : State) : (elUsing el s).2.regs = s.regs := by
  simp only [elUsing, elK_regs, bump_regs, isSecureBelowEL3_regs]

theorem isSecureEL2Enabled_run (s : State) :
    IsSecureEL2Enabled () s = .ok (isSecureEL2Enabled s).1 (isSecureEL2Enabled s).2 := by
  unfold IsSecureEL2Enabled isSecureEL2Enabled
  simp only [bind, EStateM.bind, sail_ite_apply, pure_apply, haveEL_run, HaveSecureEL2Ext,
      feature_run]
  cases h2 : haveEL s.regs EL2 <;> cases hs : featureAt s.regs .FEAT_SEL2 <;> cases h3 : haveEL
      s.regs EL3 <;>
    simp [h2, hs, h3, sail_ite_apply, pure_apply, elUsing_run EL3 s el3_ne, PreSail.readReg_apply,
      SecureOnlyImplementation, __IMPDEF_boolean, secureOnly_run, elUsing_regs] <;>
    cases (elUsing EL3 s).1 <;> simp [elUsing_regs]

theorem el2Enabled_run (s : State) : EL2Enabled () s = .ok (el2Enabled s).1 (el2Enabled s).2 := by
  unfold EL2Enabled el2Enabled
  simp only [bind, EStateM.bind, sail_ite_apply, pure_apply, haveEL_run]
  cases h2 : haveEL s.regs EL2 <;> cases h3 : haveEL s.regs EL3 <;>
    simp [h2, h3, sail_ite_apply, pure_apply, scrGen_run, isSecureEL2Enabled_run, bump_regs] <;>
    cases hn : (_get_SCRType_NS (scrGen s.regs) == 1#1) <;> simp_all [isSecureEL2Enabled_run,
        pure_apply]

theorem isSecureEL2Enabled_regs (s : State) : (isSecureEL2Enabled s).2.regs = s.regs := by
  unfold isSecureEL2Enabled; repeat' split <;> simp [elUsing_regs]

theorem el2Enabled_regs (s : State) : (el2Enabled s).2.regs = s.regs := by
  unfold el2Enabled
  by_cases h2 : haveEL s.regs EL2 <;> by_cases h3 : haveEL s.regs EL3 <;>
    by_cases hn : _get_SCRType_NS (scrGen s.regs) = 1#1 <;> simp [h2, h3, hn,
        isSecureEL2Enabled_regs, bump_regs]

theorem elIsInHost0_run (s : State) : ELIsInHost EL0 s = .ok (elIsInHost0 s).1 (elIsInHost0 s).2 :=
    by
  unfold ELIsInHost elIsInHost0
  simp only [bind, EStateM.bind, sail_ite_apply, pure_apply, HaveVirtHostExt, feature_run]
  cases hv : featureAt s.regs .FEAT_VHE
  · simp [hv, pure_apply]
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, elUsing_run EL2 s el2_ne]
  cases hu : (elUsing EL2 s).1
  · simp (config := {decide := true}) [hu, sail_ite_apply, pure_apply, el2Enabled_run,
      PreSail.readReg_apply]
    cases he : (el2Enabled (elUsing EL2 s).2).1 <;> simp [he, pure_apply, el2Enabled_regs,
        elUsing_regs]
  · simp [hu, pure_apply]

theorem elIsInHost0_regs (s : State) : (elIsInHost0 s).2.regs = s.regs := by
  unfold elIsInHost0; dsimp only
  by_cases hv : featureAt s.regs .FEAT_VHE <;> by_cases hu : (elUsing EL2 s).1 <;>
    by_cases he : (el2Enabled (elUsing EL2 s).2).1 <;> simp [hv, hu, he, elUsing_regs,
        el2Enabled_regs]

theorem s1Regime0_run (s : State) : S1TranslationRegime EL0 s = .ok (s1Regime0 s).1 (s1Regime0 s).2
    := by
  unfold S1TranslationRegime s1Regime0
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, sail_ite_apply,
      pure_apply,
    haveEL_run, HaveVirtHostExt, feature_run]
  cases h3 : haveEL s.regs EL3
  · cases hv : featureAt s.regs .FEAT_VHE <;> simp [hv, pure_apply, elIsInHost0_run]
  · simp only [↓reduceIte, elUsing_run EL3 s el3_ne]
    cases hu : (elUsing EL3 s).1
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_apply, elUsing_regs]
      cases hv : featureAt s.regs .FEAT_VHE <;> simp [hv, pure_apply, elIsInHost0_run, elUsing_regs]
    · simp only [↓reduceIte, PreSail.readReg_apply, pure_apply, elUsing_regs]
      cases hn : (_get_SCR_Type_NS (Register.SCR.get s.regs) == 0#1) <;>
        cases hv : featureAt s.regs .FEAT_VHE <;> simp_all [pure_apply, elIsInHost0_run,
            elUsing_regs]

theorem regSel (b : Bool) :
    (if b = true then EL2 else EL1) = EL1 ∨ (if b = true then EL2 else EL1) = EL2 ∨ (if b = true
        then EL2 else EL1) = EL3 := by
  cases b <;> simp

theorem s1Regime0_cases (s : State) : (s1Regime0 s).1 = EL1 ∨ (s1Regime0 s).1 = EL2 ∨ (s1Regime0
    s).1 = EL3 := by
  unfold s1Regime0; dsimp only
  generalize (if haveEL s.regs EL3 = true then _ else _ : Bool × State) = p
  generalize (if featureAt p.2.regs .FEAT_VHE = true then _ else _ : Bool × State) = q
  cases p.1 <;> cases q.1 <;> simp

theorem s1Regime0_regs (s : State) : (s1Regime0 s).2.regs = s.regs := by
  unfold s1Regime0; dsimp only
  by_cases h3 : haveEL s.regs EL3 <;> by_cases hu : (elUsing EL3 s).1 <;>
    by_cases hn : (_get_SCR_Type_NS (Register.SCR.get s.regs) == 0#1) = true <;>
    by_cases hv : featureAt s.regs .FEAT_VHE <;> simp_all [elUsing_regs, elIsInHost0_regs]

theorem el21 : EL2 ≠ EL1 := by decide
theorem el31 : EL3 ≠ EL1 := by decide
theorem el32 : EL3 ≠ EL2 := by decide

theorem bump_cs (n : Nat) (s : State) : (bumpState n s).choiceState = s.choiceState := rfl

theorem tbiPre_cases (s : State) : (tbiPre s).1 = EL1 ∨ (tbiPre s).1 = EL2 ∨ (tbiPre s).1 = EL3 :=
  s1Regime0_cases _

theorem tbiPre_regs (s : State) : (tbiPre s).2.regs = s.regs := by
  simp [tbiPre, s1Regime0_regs, bump_regs]

theorem tbiPre_ne (s : State) : (tbiPre s).1 ≠ EL0 := by
  rcases s1Regime0_cases (bumpState 568 (bumpState 567 s)) with
      h | h | h <;> simp [tbiPre, h] <;> decide

set_option maxHeartbeats 4000000 in
theorem effTbi0_run (addr : BitVec 64) (isInstr : Bool) (s : State) (ok : effTbiOk s = true) :
    EffectiveTBI addr isInstr EL0 s = .ok (effTbi0 addr isInstr s).1 (effTbi0 addr isInstr s).2 :=
        by
  unfold EffectiveTBI
  simp only [bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
      get, getThe,
    MonadStateOf.get, EStateM.get, pure, EStateM.pure, haveEL_run, bump_regs]
  simp only [haveEL, beq_self_eq_true, Bool.true_or, ↓reduceIte, ArmFull.assert, PreSail.assert,
      pure_apply,
    sail_ite_apply]
  have hpre : s1Regime0 (bumpState 568 (bumpState 567 s)) = tbiPre s := rfl
  simp only [s1Regime0_run, hpre, elUsing_run _ _ (tbiPre_ne s)]
  have hok : (elUsing (tbiPre s).1 (tbiPre s).2).1 = false := by simpa [effTbiOk] using ok
  simp only [hok, Bool.not_false, ↓reduceIte]
  have hr : (elUsing (tbiPre s).1 (tbiPre s).2).2.regs = s.regs := by rw [elUsing_regs, tbiPre_regs]
  rcases tbiPre_cases s with h | h | h <;>
  by_cases hb : BitVec.join1 [BitVec.access addr 55] = 1#1 <;>
  cases hp : featureAt s.regs .FEAT_PAuth
  all_goals first
    | (simp [h, hb, hp, effTbi0, tbiPair, bit55, drawBit1, bump_cs, HavePACExt, feature_run,
         elUsing_regs,
        tbiPre_regs, ite_ok, el21, el31, el32, PreSail.readReg_apply, sail_ite_apply, pure_apply,
            EStateM.bind, EStateM.pure]; done)
    | (cases hv : featureAt s.regs .FEAT_VHE <;>
       simp [h, hb, hp, hv, effTbi0, tbiPair, bit55, drawBit1, bump_cs, HavePACExt, HaveVirtHostExt,
         feature_run, PreSail.readReg_apply, sail_ite_apply, pure_apply, EStateM.bind, EStateM.pure,
         elIsInHost0_run, elIsInHost0_regs, elUsing_regs, tbiPre_regs, ite_ok, el21, el31, el32] <;>
       cases hh : (elIsInHost0 (elUsing EL2 (tbiPre s).2).2).1 <;>
       simp [hh, hb, hp, elIsInHost0_regs, elUsing_regs, tbiPre_regs, feature_run,
           PreSail.readReg_apply,
         HavePACExt, EStateM.bind, EStateM.pure, pure_apply, ite_ok, el21, el31, el32])

theorem s1Regime0_ne (s : State) : (s1Regime0 s).1 ≠ EL0 := by
  rcases s1Regime0_cases s with h | h | h <;> rw [h] <;> decide

theorem addrTop0_run (addr : BitVec 64) (isInstr : Bool) (s : State) (ok : addrTopOk s = true) :
    AddrTop addr isInstr EL0 s = .ok (addrTop0 addr isInstr s).1 (addrTop0 addr isInstr s).2 := by
  unfold AddrTop addrTop0
  simp only [bind, EStateM.bind, haveEL_run, haveEL, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      ArmFull.assert,
    PreSail.assert, pure_apply, sail_ite_apply, s1Regime0_run, elUsing_run _ _ (s1Regime0_ne s)]
  cases hu : (elUsing (s1Regime0 s).1 (s1Regime0 s).2).1
  · have hok : effTbiOk (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2 = true := by
      simpa [addrTopOk, hu] using ok
    simp [hu, effTbi0_run _ _ _ hok, pure_apply, EStateM.pure]
  · simp [hu, pure_apply, EStateM.pure]

theorem addrTop0_range (addr : BitVec 64) (isInstr : Bool) (s : State) :
    (addrTop0 addr isInstr s).1 = 31 ∨ (addrTop0 addr isInstr s).1 = 55 ∨ (addrTop0 addr isInstr
        s).1 = 63 := by
  unfold addrTop0; dsimp only
  split
  · simp
  · split <;> simp

theorem branchAddr0_run (v : BitVec 64) (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (ok : addrTopOk s = true) :
    AArch64_BranchAddr v EL0 s = .ok (branchAddr0 v s).1 (branchAddr0 v s).2 := by
  unfold AArch64_BranchAddr branchAddr0
  simp only [bind, EStateM.bind, usingAArch32_run s nrw aa64, Bool.not_false, ArmFull.assert,
      PreSail.assert,
    ↓reduceIte, pure_apply, sail_ite_apply, addrTop0_run v true s ok]
  rcases addrTop0_range v true s with h | h | h <;>
    simp (config := {decide := true}) [h, pure_apply, EStateM.pure, EL0, EL1]

theorem effTbi0_regs (addr : BitVec 64) (i : Bool) (s : State) : (effTbi0 addr i s).2.regs = s.regs
    := by
  unfold effTbi0 tbiPair; dsimp only
  repeat' split
  all_goals simp [elUsing_regs, tbiPre_regs, elIsInHost0_regs]

theorem addrTop0_regs (addr : BitVec 64) (i : Bool) (s : State) : (addrTop0 addr i s).2.regs =
    s.regs := by
  unfold addrTop0; dsimp only
  split <;> simp [elUsing_regs, s1Regime0_regs, effTbi0_regs]

theorem branchAddr0_regs (v : BitVec 64) (s : State) : (branchAddr0 v s).2.regs = s.regs := by
  unfold branchAddr0; dsimp only
  split <;> simp [addrTop0_regs]

theorem haveAArch32EL_false (r : Regs) (h : noAArch32Above r) (el : BitVec 2) (hne : el ≠ EL0) :
    haveAArch32EL r el = false := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases bit2_cases el with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  all_goals simp (config := {decide := true}) [haveAArch32EL, h1, h2, h3, EL0, EL1, EL2]

theorem elUsing_false (el : BitVec 2) (s : State) (h : noAArch32Above s.regs) (hne : el ≠ EL0) :
    (elUsing el s).1 = false := by
  have hk := haveAArch32EL_false s.regs h el hne
  have hk' : haveAArch32EL (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs el = false :=
      by
    rw [bump_regs, bump_regs, isSecureBelowEL3_regs]; exact hk
  simp [elUsing, elK, hk']

theorem effTbiOk_of (s : State) (h : noAArch32Above s.regs) : effTbiOk s = true := by
  have h' : noAArch32Above (tbiPre s).2.regs := by rw [tbiPre_regs]; exact h
  simp [effTbiOk, elUsing_false _ _ h' (tbiPre_ne s)]

theorem addrTopOk_of (s : State) (h : noAArch32Above s.regs) : addrTopOk s = true := by
  have h' : noAArch32Above (s1Regime0 s).2.regs := by rw [s1Regime0_regs]; exact h
  have h'' : noAArch32Above (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2.regs := by
    rw [elUsing_regs, s1Regime0_regs]; exact h
  simp [addrTopOk, effTbiOk_of _ h'']

theorem elK_false_rw (el : BitVec 2) (sec : Bool) (s : State) (h : aa64RegimeBits s.regs)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (hne : el ≠ EL0) : (elK el sec s).1.2 = false := by
  obtain ⟨h1, h2⟩ := h
  have h64 : haveAArch64 s.regs = true := by simp [haveAArch64, aa]
  have hne' : (el == EL0) = false := by simpa using hne
  unfold elK; dsimp only
  split
  · rfl
  split
  · rfl
  simp only [h64, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [Register.SCR_EL3, Register.HCR_EL2] at h1 h2
  simp [h1, h2, hne']

theorem elUsing_false_rw (el : BitVec 2) (s : State) (h : aa64RegimeBits s.regs)
    (aa : featureAt s.regs .FEAT_AA64EL0 = true) (hne : el ≠ EL0) : (elUsing el s).1 = false := by
  have e : (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs = s.regs := by
    rw [bump_regs, bump_regs, isSecureBelowEL3_regs]
  have h' : aa64RegimeBits (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs := by
      rw [e]; exact h
  have aa' : featureAt (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs .FEAT_AA64EL0 =
      true := by
    rw [e]; exact aa
  exact elK_false_rw el _ _ h' aa' hne

theorem addrTopOk_rw (s : State) (h : aa64RegimeBits s.regs) (aa : featureAt s.regs .FEAT_AA64EL0 =
    true) :
    addrTopOk s = true := by
  have e : (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2.regs = s.regs := by
      rw [elUsing_regs, s1Regime0_regs]
  have e2 : (tbiPre (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2).2.regs = s.regs := by
      rw [tbiPre_regs, e]
  have := elUsing_false_rw (tbiPre (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2).1
    (tbiPre (elUsing (s1Regime0 s).1 (s1Regime0 s).2).2).2 (by rw [e2]; exact h) (by
        rw [e2]; exact aa) (tbiPre_ne _)
  simp [addrTopOk, effTbiOk, this]


/-- Readiness discharges the regime assertions of `AddrTop` / `EffectiveTBI` at EL0. -/
theorem addrTopOk_of_ready {f : Form} (s : State) (ready : UserReady f s) : addrTopOk s = true :=
  addrTopOk_of s ready.noAArch32Above

theorem branchAddr0_run_of_ready {f : Form} (v : BitVec 64) (s : State) (ready : UserReady f s) :
    AArch64_BranchAddr v EL0 s = .ok (branchAddr0 v s).1 (branchAddr0 v s).2 :=
  branchAddr0_run v s ready.aarch64 ready.aa64el0 (addrTopOk_of_ready s ready)

end
end IsaWitness.Std.Regime
