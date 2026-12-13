/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Security
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess

@[expose] public section

-- CORE: total transcription of the model's security-state query at EL0, the base of every access
-- descriptor.
/-!
# The security state of an EL0 access

`SecurityStateAtEL EL0` as a function of the registers. Its one draw (site 503) is unused. Under
FEAT_RME the model
reaches `Unreachable` for two `SCR_EL3.{NSE, NS}` encodings: `10`, and `00` without FEAT_SEL2. The
schema's
`SecurityEncodingValid` (`UserReady.securityEncoding`, v2.3.1) excludes exactly those.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

noncomputable section

theorem haveEL3_eq (r : Regs) : haveEL r EL3 = rmeEL3 r := by
  simp [haveEL, rmeEL3, EL0, EL1, EL2, EL3]

theorem security0State_regs (s : State) : (security0State s).regs = s.regs := by
  unfold security0State; repeat' split <;> simp [elUsing_regs, bump_regs]

theorem haveSecureState_run (s : State) : HaveSecureState () s = .ok (haveSecureState s.regs) s :=
    by
  unfold HaveSecureState haveSecureState
  simp only [bind, EStateM.bind, haveEL_run, HaveRME, HaveSecureEL2Ext, feature_run, sail_ite_apply,
      pure_apply]
  cases h3 : haveEL s.regs EL3 <;> cases hr : featureAt s.regs .FEAT_RME <;> cases hs : featureAt
      s.regs .FEAT_SEL2 <;>
    simp [h3, hr, hs, SecureOnlyImplementation, __IMPDEF_boolean, secureOnly_run, bind,
        EStateM.bind, pure,
      EStateM.pure, feature_run]

theorem effectiveNS_run (s : State) : EffectiveSCR_EL3_NS () s = .ok (effectiveSCR_EL3_NS s.regs) s
    := by
  unfold EffectiveSCR_EL3_NS effectiveSCR_EL3_NS
  simp only [bind, EStateM.bind, haveSecureState_run, haveEL_run, sail_ite_apply, pure_apply, ←
      haveEL3_eq]
  unfold haveSecureState
  cases h3 : haveEL s.regs EL3 <;> cases hr : featureAt s.regs .FEAT_RME <;> cases hs : featureAt
      s.regs .FEAT_SEL2 <;>
    simp [h3, hr, hs, PreSail.readReg_apply, bind, EStateM.bind, pure, EStateM.pure]

theorem elUsing3_false (s : State) (h32 : noAArch32Above s.regs) : (elUsing EL3 s).1 = false := by
  have h := haveAArch32EL_false s.regs h32 EL3 el3_ne
  unfold elUsing elK
  simp [bump_regs, isSecureBelowEL3_regs, h]

theorem securityStateAtEL0_run (s : State) (h32 : noAArch32Above s.regs) (hv : SecurityEncodingValid
    s.regs) :
    SecurityStateAtEL EL0 s = .ok (security0 s.regs) (security0State s) := by
  have label : ((liftM (PreSail.occLabel 503) : SailME SecurityState ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) ChoiceLabel)) s = .ok (.ok (nextLabel 503
          s))
        (bumpState 503 s) := lift_ok _ _ _ _ (occLabel_run _ _)
  have draw (l : ChoiceLabel) (t : State) : ((liftM (undefined_bitvector_at l 2) : SailME
      SecurityState (BitVec 2)) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 2))) t =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) l t.choiceState)) t := lift_ok _ _ _ _
          rfl
  have feat (f : Feature) (t : State) : ((liftM (IsFeatureImplemented f) : SailME SecurityState
      Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok (featureAt t.regs f))
          t :=
    lift_ok _ _ _ _ (feature_run f t)
  have hel (el : BitVec 2) (t : State) : ((liftM (HaveEL el) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok (haveEL t.regs el)) t
          :=
    lift_ok _ _ _ _ (haveEL_run el t)
  have hns (t : State) : ((liftM (EffectiveSCR_EL3_NS ()) : SailME SecurityState (BitVec 1)) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 1))) t = .ok (.ok
          (effectiveSCR_EL3_NS t.regs)) t :=
    lift_ok _ _ _ _ (effectiveNS_run t)
  have hso (t : State) : ((liftM (SecureOnlyImplementation ()) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok true) t :=
    lift_ok _ _ _ _ (secureOnly_run t)
  have hu3 (t : State) (h : noAArch32Above t.regs) : ((liftM (ELUsingAArch32 EL3) : SailME
      SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok false) (elUsing EL3
          t).2 := by
    rw [← elUsing3_false t h]; exact lift_ok _ _ _ _ (elUsing_run EL3 t el3_ne)
  have hpu (t : State) : ((liftM (EStateM.pure () : SailM Unit) : SailME SecurityState Unit) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) t = .ok (.ok ()) t := lift_ok _ _
          _ _ rfl
  have hep : ∀ (X : Type) (x : X) (t : State), (EStateM.pure x : EStateM (Sail.Error exception)
      State X) t = .ok x t :=
    fun _ _ _ => rfl
  have h32' : noAArch32Above (bumpState 503 s).regs := h32
  have hu3' := hu3 _ h32'
  have hb : (bumpState 503 s).regs = s.regs := rfl
  unfold SecurityStateAtEL SailME.run PreSail.PreSailME.run security0 security0State
  cases hr : featureAt s.regs .FEAT_RME
  · cases h3 : haveEL s.regs EL3
    · simp [hr, h3, HaveRME, HaveSecureEL2Ext, bind, EStateM.bind, ExceptT.bind, ExceptT.run,
        ExceptT.mk,
        ExceptT.bindCont, label, draw, feat, hel, hns, hso, hpu, lift_read (β := SecurityState),
            pure, ExceptT.pure,
        EStateM.pure, hb, sail_ite_apply, SailME.throw, PreSail.PreSailME.throw, show EL0 ≠ EL3 by
            decide]
    · cases hn : (_get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) == 1#1) <;>
      simp_all [HaveRME, HaveSecureEL2Ext, bind, EStateM.bind, ExceptT.bind, ExceptT.run,
          ExceptT.mk,
        ExceptT.bindCont, label, draw, feat, hel, hns, hso, hpu, lift_read (β := SecurityState),
            pure, ExceptT.pure,
        EStateM.pure, hb, sail_ite_apply, SailME.throw, PreSail.PreSailME.throw, ArmFull.assert,
            PreSail.assert,
        elUsing_regs, show EL0 ≠ EL3 by decide, show EL0 ≠ EL2 by decide]
  · have hv' := hv hr
    simp only [nseNS] at hv'
    rcases hv' with h | h | ⟨h, hs⟩ <;>
    · have h2 : _get_SCR_EL3_Type_NSE (s.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) +++
        effectiveSCR_EL3_NS s.regs = _ := h
      simp [hr, h, h2, HaveRME, HaveSecureEL2Ext, bind, EStateM.bind, ExceptT.bind, ExceptT.run,
          ExceptT.mk,
        ExceptT.bindCont, label, draw, feat, hel, hns, hso, hpu, hep, lift_read (β :=
            SecurityState), pure,
        ExceptT.pure, EStateM.pure, hb, sail_ite_apply, SailME.throw, PreSail.PreSailME.throw,
            nseNS,
        MonadExceptOf.throw, throwThe, show EL0 ≠ EL3 by decide] <;> simp_all


end

end IsaWitness.Std.Mem
