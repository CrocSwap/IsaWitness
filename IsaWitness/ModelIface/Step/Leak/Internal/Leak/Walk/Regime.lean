/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Step.Shims

/-! `TranslationRegime EL0` with FEAT_RME off is a register function (`regimeV`), at every Exception
    level. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

@[expose] public section
namespace IsaWitness.Std.Leak.WalkRegime
set_option autoImplicit false

/-- `IsSecureBelowEL3`, value. -/
@[expose] def secBelowR (r : Regs) : Bool :=
  if haveEL r EL3 then _get_SCRType_NS (scrGen r) == 0#1
  else if haveEL r EL2 && (!featureAt r .FEAT_SEL2 || !haveAArch64 r) then false
  else true

/-- `ELUsingAArch32 el`, value, for `el ≠ EL0`. -/
@[expose] def elUsingR (el : BitVec 2) (r : Regs) : Bool :=
  let secure := secBelowR r
  if !haveAArch32EL r el then false
  else if secure && el == EL2 then false
  else if !haveAArch64 r then true
  else
    let scr3 := Register.SCR_EL3.get r
    let hcr := Register.HCR_EL2.get r
    let below : Bool :=
      if haveEL r EL3 && (!secure || !featureAt r .FEAT_SEL2 || _get_SCR_EL3_Type_EEL2 scr3 == 0#1)
      then _get_SCR_EL3_Type_RW scr3 == 0#1 else false
    let atEl1 : Bool :=
      if below then true
      else if haveEL r EL2 &&
          (!secure || (featureAt r .FEAT_SEL2 && _get_SCR_EL3_Type_EEL2 scr3 == 1#1)) &&
          !(featureAt r .FEAT_VHE && (_get_HCR_EL2_Type_E2H hcr +++ _get_HCR_EL2_Type_TGE hcr) ==
            0b11#2)
      then _get_HCR_EL2_Type_RW hcr == 0#1 else false
    (below && el != EL3) || (atEl1 && (el == EL1 || el == EL0))

theorem secBelow_fst (s : State) : (isSecureBelowEL3 s).1 = secBelowR s.regs := by
  unfold isSecureBelowEL3 secBelowR; split <;> (try split) <;> rfl

theorem elUsing_fst (el : BitVec 2) (s : State) (hne : el ≠ EL0) : (elUsing el s).1 = elUsingR el
    s.regs :=
  by
  have he : (el == EL0) = false := by simpa using hne
  simp only [elUsing, elK, elUsingR, bump_regs, isSecureBelowEL3_regs, secBelow_fst, he,
             Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  repeat' split <;> try rfl

/-- `EL2Enabled`, value. -/
@[expose] def el2EnabledR (r : Regs) : Bool :=
  if haveEL r EL2 then
    if !haveEL r EL3 then true
    else if _get_SCRType_NS (scrGen r) == 1#1 then true
    else featureAt r .FEAT_SEL2 && !elUsingR EL3 r && _get_SCR_EL3_Type_EEL2
        (Register.SCR_EL3.get r) == 1#1
  else false

theorem el2Enabled_fst (s : State) : (el2Enabled s).1 = el2EnabledR s.regs := by
  unfold el2Enabled el2EnabledR isSecureEL2Enabled
  cases h2 : haveEL s.regs EL2 <;> cases h3 : haveEL s.regs EL3 <;> cases hs : featureAt s.regs
      .FEAT_SEL2 <;>
    simp [h2, h3, hs, bump_regs, elUsing_fst EL3 _ el3_ne] <;> split <;> simp_all

/-- `ELIsInHost EL0`, value. -/
@[expose] def host0R (r : Regs) : Bool :=
  featureAt r .FEAT_VHE && !elUsingR EL2 r && el2EnabledR r &&
    ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) +++ _get_HCR_EL2_Type_TGE
      (Register.HCR_EL2.get r)) == 0b11#2)

theorem host0_fst (s : State) : (elIsInHost0 s).1 = host0R s.regs := by
  unfold elIsInHost0 host0R
  cases hv : featureAt s.regs .FEAT_VHE
  · simp
  · have hu := elUsing_fst EL2 s el2_ne
    have hq := el2Enabled_fst (elUsing EL2 s).2
    rw [elUsing_regs] at hq
    cases hb : (elUsing EL2 s).1 <;> rw [hb] at hu <;> simp only [← hu, hq, hb] <;>
      cases el2EnabledR s.regs <;> simp

/-- `SecurityStateAtEL el` with FEAT_RME off: `none` is the failed `EL2Enabled` assertion. -/
@[expose] def secV (el : BitVec 2) (r : Regs) : Option SecurityState :=
  if !haveEL r EL3 then some .SS_Secure
  else if el == EL3 then some .SS_Secure
  else if el == EL2 && !el2EnabledR r then none
  else some (if elUsingR EL3 r then
      (if _get_SCR_Type_NS (Register.SCR.get r) == 1#1 then .SS_NonSecure else .SS_Secure)
    else (if _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) == 1#1 then .SS_NonSecure else
          .SS_Secure))

theorem secAt_spec (el : BitVec 2) (s : State) (hr : featureAt s.regs .FEAT_RME = false) :
    match SecurityStateAtEL el s with
    | .ok v u => secV el s.regs = some v ∧ u.regs = s.regs
    | .error _ _ => secV el s.regs = none := by
  have label : ((liftM (PreSail.occLabel 503) : SailME SecurityState ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) ChoiceLabel)) s = .ok (.ok
          (nextLabel 503 s))
        (bumpState 503 s) := lift_ok _ _ _ _ (occLabel_run _ _)
  have draw (l : ChoiceLabel) (t : State) :
      ((liftM (undefined_bitvector_at l 2) : SailME SecurityState (BitVec 2)) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 2))) t =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) l t.choiceState)) t :=
        lift_ok _ _ _ _ rfl
  have feat (f : Feature) (t : State) :
      ((liftM (IsFeatureImplemented f) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok
          (featureAt t.regs f)) t :=
    lift_ok _ _ _ _ (feature_run f t)
  have hel (e : BitVec 2) (t : State) : ((liftM (HaveEL e) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok
          (haveEL t.regs e)) t :=
    lift_ok _ _ _ _ (haveEL_run e t)
  have hso (t : State) : ((liftM (SecureOnlyImplementation ()) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok true) t :=
    lift_ok _ _ _ _ (secureOnly_run t)
  have hu3 (t : State) : ((liftM (ELUsingAArch32 EL3) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t =
        .ok (.ok (elUsingR EL3 t.regs)) (elUsing EL3 t).2 := by
    rw [← elUsing_fst EL3 t el3_ne]; exact lift_ok _ _ _ _ (elUsing_run EL3 t el3_ne)
  have he2 (t : State) : ((liftM (EL2Enabled ()) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t =
        .ok (.ok (el2EnabledR t.regs)) (el2Enabled t).2 := by
    rw [← el2Enabled_fst t]; exact lift_ok _ _ _ _ (el2Enabled_run t)
  have hpu (t : State) : ((liftM (EStateM.pure () : SailM Unit) : SailME SecurityState Unit) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) t = .ok (.ok
          ()) t := lift_ok _ _ _ _ rfl
  have hth (e : Sail.Error exception) (t : State) :
      ((liftM (throw e : SailM Unit) : SailME SecurityState Unit) :
        SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) t = .error e t := rfl
  have hb : (bumpState 503 s).regs = s.regs := rfl
  unfold SecurityStateAtEL SailME.run PreSail.PreSailME.run secV
  rcases bit2_cases el with rfl | rfl | rfl | rfl <;>
  cases h3 : haveEL s.regs EL3 <;> cases he : el2EnabledR s.regs <;> cases hu : elUsingR EL3 s.regs
      <;>
  simp [hr, h3, he, hu, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
    ExceptT.bindCont, label, draw, feat, hel, hso, hu3, he2, hpu, hth, lift_read
        (β := SecurityState), pure, ExceptT.pure,
    EStateM.pure, hb, sail_ite_apply, SailME.throw, PreSail.PreSailME.throw, ArmFull.assert,
        PreSail.assert,
    elUsing_regs, el2Enabled_regs, show (0#2 == EL3) = false by decide, show (1#2 == EL3) = false by
        decide,
    show (2#2 == EL3) = false by decide, show (3#2 == EL3) = true by decide, show (0#2 == EL2) =
        false by decide,
    show (1#2 == EL2) = false by decide, show (2#2 == EL2) = true by decide, show (0#2 != EL2) =
        true by decide,
    show (1#2 != EL2) = true by decide, show (2#2 != EL2) = false by decide]

/-- `TranslationRegime EL0` with FEAT_RME off, as a register function. -/
@[expose] def regimeV (r : Regs) : Option Regime :=
  (secV r.PSTATE.EL r).map fun sec =>
    if sec == .SS_Secure && elUsingR EL3 r then .Regime_EL30 else if host0R r then .Regime_EL20 else
        .Regime_EL10

theorem runVal_regime (s : State) (hr : featureAt s.regs .FEAT_RME = false) :
    IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = regimeV s.regs := by
  have hs := secAt_spec s.regs.PSTATE.EL s hr
  have hc : CurrentSecurityState () s = SecurityStateAtEL s.regs.PSTATE.EL s := by
    unfold CurrentSecurityState; simp only [bind, EStateM.bind, PreSail.readReg_apply]; rfl
  unfold IsaWitness.Std.Translate.runVal TranslationRegime regimeV
  simp only [show (EL0 == EL3) = false by decide, show (EL0 == EL2) = false by decide,
    show (EL0 == EL1) = false by decide, show (EL0 == EL0) = true by decide, Bool.false_eq_true,
        ↓reduceIte,
    bind, EStateM.bind, hc]
  cases hres : SecurityStateAtEL s.regs.PSTATE.EL s with
  | error e u => rw [hres] at hs; simp [hs]
  | ok v u =>
    rw [hres] at hs
    obtain ⟨hv, hu⟩ := hs
    have hh (w : State) (hw : w.regs = s.regs) : ELIsInHost EL0 w = .ok (host0R s.regs)
        (elIsInHost0 w).2 :=
      by
      rw [← hw, ← host0_fst]; exact elIsInHost0_run w
    have h3 := elUsing_run EL3 u el3_ne
    rw [elUsing_fst EL3 u el3_ne, hu] at h3
    have hu3 : (elUsing EL3 u).2.regs = s.regs := (elUsing_regs EL3 u).trans hu
    simp only [hv, Option.map_some]
    cases v <;> cases hb : elUsingR EL3 s.regs <;>
      simp (config := {decide := true})
          [hb, h3, hh _ hu3, hh _ hu, pure, EStateM.bind, EStateM.pure] <;>
      split <;> simp_all

theorem regimeV_congr {r r' : Regs} (el : r.PSTATE.EL = r'.PSTATE.EL)
    (scr3 : r.bank_BitVec_64 Bank_BitVec_64.SCR_EL3 = r'.bank_BitVec_64 Bank_BitVec_64.SCR_EL3)
    (scr : r.bank_BitVec_32 Bank_BitVec_32.SCR = r'.bank_BitVec_32 Bank_BitVec_32.SCR)
    (hcr : r.bank_BitVec_64 Bank_BitVec_64.HCR_EL2 = r'.bank_BitVec_64 Bank_BitVec_64.HCR_EL2)
    (fi : r.FeatureImpl = r'.FeatureImpl) : regimeV r' = regimeV r := by
  have hf : ∀ f, featureAt r' f = featureAt r f := fun f => featureAt_congr fi.symm f
  have e3 : Register.SCR_EL3.get r' = Register.SCR_EL3.get r := scr3.symm
  have e1 : Register.SCR.get r' = Register.SCR.get r := scr.symm
  have eh : Register.HCR_EL2.get r' = Register.HCR_EL2.get r := hcr.symm
  have c1 : secBelowR r' = secBelowR r := by
      simp only [secBelowR, haveEL, haveAArch64, scrGen, hf, e3, e1] <;> rfl
  have c2 : ∀ x, elUsingR x r' = elUsingR x r := fun x => by
    simp only [elUsingR, c1, haveEL, haveAArch32EL, haveAArch64, hf, e3, eh] <;> rfl
  have c3 : el2EnabledR r' = el2EnabledR r := by
      simp only [el2EnabledR, c2, haveEL, haveAArch64, scrGen, hf, e3, e1] <;> rfl
  have c4 : host0R r' = host0R r := by simp only [host0R, c2, c3, hf, eh] <;> rfl
  have c5 : ∀ x, secV x r' = secV x r := fun x => by simp only [secV, c2, c3, haveEL, hf, e3, e1]
      <;> rfl
  simp only [regimeV, c2, c4, c5, ← el]

/-- `TranslationRegime EL0` transports along the five registers it reads, given FEAT_RME off. -/
theorem regime0_congr {s t : State} (hr : featureAt s.regs .FEAT_RME = false)
    (el : s.regs.PSTATE.EL = t.regs.PSTATE.EL)
    (scr3 : s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3 = t.regs.bank_BitVec_64
     Bank_BitVec_64.SCR_EL3)
    (scr : s.regs.bank_BitVec_32 Bank_BitVec_32.SCR = t.regs.bank_BitVec_32 Bank_BitVec_32.SCR)
    (hcr : s.regs.bank_BitVec_64 Bank_BitVec_64.HCR_EL2 = t.regs.bank_BitVec_64
     Bank_BitVec_64.HCR_EL2)
    (fi : s.regs.FeatureImpl = t.regs.FeatureImpl) :
    IsaWitness.Std.Translate.runVal (TranslationRegime EL0) t =
      IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s := by
  rw [runVal_regime t ((featureAt_congr fi.symm _).trans hr), runVal_regime s hr]
  exact regimeV_congr el scr3 scr hcr fi

end IsaWitness.Std.Leak.WalkRegime
