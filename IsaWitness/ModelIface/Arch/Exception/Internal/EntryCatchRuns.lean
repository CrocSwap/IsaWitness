/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityState
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! Exception catch reaches its normal return when the catch controls are quiet.
The no-RME SecurityStateAtEL proof is adapted from modsys's census row 591 work. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.SimdAccess IsaWitness.Std.Kit.StepRuntime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem securityAtEL_noRme_class (el : BitVec 2) (s : State)
    (noRME : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (enabled : el = EL2 → (el2Enabled s).1 = true) :
    ∃ v t, SecurityStateAtEL el s = .ok v t ∧ (v = .SS_Secure ∨ v = .SS_NonSecure) := by
  have label : ((liftM (PreSail.occLabel 503) : SailME SecurityState ChoiceLabel) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) ChoiceLabel)) s =
      .ok (.ok (nextLabel 503 s)) (bumpState 503 s) := lift_ok _ _ _ _ (occLabel_run _ _)
  have draw (l : ChoiceLabel) (t : State) :
      ((liftM (undefined_bitvector_at l 2) : SailME SecurityState (BitVec 2)) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) (BitVec 2))) t =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2) l t.choiceState)) t := lift_ok _ _ _ _
          rfl
  have feat (f : Feature) (t : State) : ((liftM (IsFeatureImplemented f) : SailME SecurityState
      Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t =
       .ok (.ok (featureAt t.regs f)) t := lift_ok _ _ _ _ (feature_run f t)
  have hel (e : BitVec 2) (t : State) : ((liftM (HaveEL e) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t =
       .ok (.ok (haveEL t.regs e)) t := lift_ok _ _ _ _ (IsaWitness.Std.Regime.haveEL_run e t)
  have hso (t : State) : ((liftM (SecureOnlyImplementation ()) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t = .ok (.ok true) t :=
    lift_ok _ _ _ _ (secureOnly_run t)
  have hu3 (t : State) (h : noAArch32Above t.regs) :
      ((liftM (ELUsingAArch32 EL3) : SailME SecurityState Bool) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) t =
      .ok (.ok false) (elUsing EL3 t).2 := by
    rw [← elUsing3_false t h]
    exact lift_ok _ _ _ _ (elUsing_run EL3 t el3_ne)
  have hpu (t : State) : ((liftM (EStateM.pure () : SailM Unit) : SailME SecurityState Unit) :
      SailM (Except (Sail.Error exception ⊕ SecurityState) Unit)) t = .ok (.ok ()) t :=
    lift_ok _ _ _ _ rfl
  let q := bumpState 503 s
  have hq : q.regs = s.regs := rfl
  have hu := hu3 q (by simpa [hq] using no32)
  have hu' := hu3 (el2Enabled q).2 (by simpa [el2Enabled_regs, hq] using no32)
  have h3feature : featureAt s.regs .FEAT_AA32EL3 = false := no32.2.2
  have hqval := IsaWitness.Std.Exception.el2Enabled_congr s q hq h3feature
  unfold SecurityStateAtEL SailME.run PreSail.PreSailME.run
  cases h3 : haveEL s.regs EL3
  · refine ⟨.SS_Secure, q, ?_, Or.inl rfl⟩
    simp [noRME, h3, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
      ExceptT.bindCont, label, draw, feat, hel, hso, pure, ExceptT.pure, EStateM.pure, q, bump_regs,
      sail_ite_apply]
  · by_cases is3 : el = EL3
    · refine ⟨.SS_Secure, q, ?_, Or.inl rfl⟩
      simp [noRME, h3, is3, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
        ExceptT.bindCont, label, draw, feat, hel, pure, ExceptT.pure, EStateM.pure, q, bump_regs,
        sail_ite_apply]
    · by_cases is2 : el = EL2
      · have on : (el2Enabled q).1 = true := hqval.trans (enabled is2)
        have hen : ((liftM (EL2Enabled ()) : SailME SecurityState Bool) :
            SailM (Except (Sail.Error exception ⊕ SecurityState) Bool)) q =
            .ok (.ok true) (el2Enabled q).2 := by
          rw [← on]
          exact lift_ok _ _ _ _ (el2Enabled_run q)
        refine ⟨(if (_get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) == 1#1)
          then .SS_NonSecure else .SS_Secure), (elUsing EL3 (el2Enabled q).2).2, ?_, by
              split <;> simp⟩
        cases hn : (_get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) == 1#1) <;>
          simp_all [noRME, h3, is3, is2, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run,
            ExceptT.mk, ExceptT.bindCont, label, draw, feat, hel, pure, ExceptT.pure, EStateM.pure,
            hpu, q, bump_regs, sail_ite_apply, lift_read (β := SecurityState), ArmFull.assert,
            PreSail.assert, el2Enabled_regs, elUsing_regs]
      · refine ⟨(if (_get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) == 1#1)
          then .SS_NonSecure else .SS_Secure), (elUsing EL3 q).2, ?_, by split <;> simp⟩
        cases hn : (_get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) == 1#1) <;>
          simp_all [noRME, h3, is3, is2, HaveRME, bind, EStateM.bind, ExceptT.bind, ExceptT.run,
            ExceptT.mk, ExceptT.bindCont, label, draw, feat, hel, pure, ExceptT.pure, EStateM.pure,
            hpu, q, bump_regs, sail_ite_apply, lift_read (β := SecurityState), ArmFull.assert,
            PreSail.assert, elUsing_regs]



theorem securityAtEL_noRme_ok (el : BitVec 2) (s : State)
    (noRME : featureAt s.regs .FEAT_RME = false) (no32 : noAArch32Above s.regs)
    (enabled : el = EL2 → (el2Enabled s).1 = true) :
    ∃ v t, SecurityStateAtEL el s = .ok v t := by
  obtain ⟨v, t, h, _⟩ := securityAtEL_noRme_class el s noRME no32 enabled
  exact ⟨v, t, h⟩

private theorem postSecurity_regs {el : BitVec 2} {s t : State} {ss : SecurityState}
    (h : SecurityStateAtEL el s = .ok ss t) : t.regs = s.regs := by
  have hf := Iesb.securityAt_regs el s
  rw [h] at hf
  exact hf

private theorem doubleLock_ok (s : State) (no32 : noAArch32Above s.regs) :
    ∃ b t, DoubleLockStatus () s = .ok b t ∧ t.regs = s.regs := by
  let u := (elUsing EL1 s).2
  have hEl : ELUsingAArch32 EL1 s = .ok false u := by
    rw [elUsing_run EL1 s (by decide), elUsing_false EL1 s no32 (by decide)]
  have hu : u.regs = s.regs := elUsing_regs EL1 s
  cases h : featureAt s.regs .FEAT_DoubleLock
  · exact ⟨false, s, by
      simp [DoubleLockStatus, HaveDoubleLock, feature_run, h, bind, EStateM.bind, pure_apply], rfl⟩
  · unfold DoubleLockStatus
    simp only [HaveDoubleLock, bind, EStateM.bind, feature_run, h, Bool.not_true,
        Bool.false_eq_true, ite_false,
      hEl, pure_apply, sail_ite_apply, PreSail.readReg_apply, IsaWitness.Std.halted_run, hu]
    split <;> simp [pure_apply, IsaWitness.Std.halted_run, hu]
    split <;> simp [hu]
    cases hHalt : haltedAt s.regs <;> simp [hHalt, hu]

omit hMF in
private def debugFor (ss : SecurityState) : SailM Bool :=
    match ss with
      | .SS_NonSecure => ExternalInvasiveDebugEnabled ()
      | .SS_Secure => ExternalSecureInvasiveDebugEnabled ()
      | .SS_Root => ExternalRootInvasiveDebugEnabled ()
      | .SS_Realm => ExternalRealmInvasiveDebugEnabled ()

private theorem invasiveDebug_ok (ss : SecurityState) (t : State) (noRme : featureAt t.regs
    .FEAT_RME = false) :
    ∃ b, debugFor ss t = .ok b t := by
  cases ss with
  | SS_NonSecure => exact ⟨_, rfl⟩
  | SS_Root =>
    simp [debugFor, ExternalRootInvasiveDebugEnabled, HaveRME, feature_run, noRme, bind,
        EStateM.bind, pure_apply]
  | SS_Realm =>
    simp [debugFor, ExternalRealmInvasiveDebugEnabled, HaveRME, feature_run, noRme, bind,
        EStateM.bind, pure_apply]
  | SS_Secure =>
    have hSecure : SecureOnlyImplementation () t = .ok true t := secureOnly_run t
    cases hh : haveEL t.regs EL3 <;>
      cases dbg : (t.regs.bank_Signal .DBGEN == .Signal_High) <;>
      cases sp : (t.regs.bank_Signal .SPIDEN == .Signal_High) <;>
      simp [debugFor, ExternalSecureInvasiveDebugEnabled, ExternalInvasiveDebugEnabled,
        IsaWitness.Std.Regime.haveEL_run, hSecure, hh, dbg, sp, bind, EStateM.bind, pure_apply,
        sail_ite_apply, PreSail.readReg_apply]

theorem haltingAllowed_ok (s : State) (noRme : featureAt s.regs .FEAT_RME = false)
    (no32 : noAArch32Above s.regs) (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    ∃ b t, HaltingAllowed () s = .ok b t := by
  by_cases halt : haltedAt s.regs = true
  · exact ⟨false, s, by
      simp [HaltingAllowed, bind, EStateM.bind, IsaWitness.Std.halted_run, halt, pure_apply]⟩
  · have halt' : haltedAt s.regs = false := Bool.eq_false_iff.mpr halt
    obtain ⟨lock, u, hu, hRegs⟩ := doubleLock_ok s no32
    cases lock
    · have enable (h : u.regs.PSTATE.EL = EL2) : (el2Enabled u).1 = true := by
        rw [IsaWitness.Std.Exception.el2Enabled_congr s u hRegs no32.2.2]
        exact enabled (by rwa [hRegs] at h)
      have noRmeU : featureAt u.regs .FEAT_RME = false := hRegs ▸ noRme
      have no32U : noAArch32Above u.regs := hRegs ▸ no32
      obtain ⟨ss, t, hSec⟩ := securityAtEL_noRme_ok u.regs.PSTATE.EL u noRmeU no32U enable
      have htRegs := postSecurity_regs hSec
      have noRmeT : featureAt t.regs .FEAT_RME = false := htRegs ▸ noRmeU
      obtain ⟨b, hb⟩ := invasiveDebug_ok ss t noRmeT
      have hCur : CurrentSecurityState () u = .ok ss t := hSec
      refine ⟨b, t, ?_⟩
      simp only [HaltingAllowed, bind, EStateM.bind, IsaWitness.Std.halted_run, halt', hu, hCur,
        pure_apply, Bool.false_eq_true, ite_false]
      exact hb
    · exact ⟨false, u, by
        simp [HaltingAllowed, bind, EStateM.bind, IsaWitness.Std.halted_run, halt', hu, pure_apply]⟩

theorem checkExceptionCatch_quiet_ok (exceptionEntry : Bool) (s : State)
    (hQuiet : CatchQuiet s) (noRme : featureAt s.regs .FEAT_RME = false)
    (no32 : noAArch32Above s.regs) (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    ∃ t, CheckExceptionCatch exceptionEntry s = .ok () t := by
  let u := bumpState 703 (bumpState 702 (bumpState 701 s))
  have hu : u.regs = s.regs := rfl
  have hEnabled (h : u.regs.PSTATE.EL = EL2) : (el2Enabled u).1 = true := by
    rw [IsaWitness.Std.Exception.el2Enabled_congr s u hu no32.2.2]
    exact enabled h
  obtain ⟨ss, v, hSec⟩ := securityAtEL_noRme_ok u.regs.PSTATE.EL u noRme no32 hEnabled
  have hv := (postSecurity_regs hSec).trans hu
  have hAtV (h : v.regs.PSTATE.EL = EL2) : (el2Enabled v).1 = true := by
    rw [IsaWitness.Std.Exception.el2Enabled_congr s v hv no32.2.2]
    exact enabled (by rwa [hv] at h)
  obtain ⟨halt, w, hHalt⟩ := haltingAllowed_ok v (hv ▸ noRme) (hv ▸ no32) hAtV
  have hp : catchPre s = .ok (ss, halt) w := by
    simp only [catchPre, bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_bool_at, PreSail.undefined_int_at, PreSail.chooseAt, EStateM.get,
      get, getThe, MonadStateOf.get, pure_apply, PreSail.readReg_apply]
    have hSecRead : SecurityStateAtEL (Register.PSTATE.get u.regs).EL u = .ok ss v := hSec
    dsimp only [u] at hSecRead
    simp only [hSecRead, hHalt]
  have hw : w.regs = s.regs := by
    have hf := catchPre_rmt s
    rw [hp] at hf
    exact congrArg Prod.fst hf
  obtain ⟨t, ht, _⟩ := catchRest_quiet exceptionEntry ss halt w (by rw [hw]; exact hQuiet)
  refine ⟨t, ?_⟩
  rw [catch_split]
  simp only [bind, EStateM.bind, hp, ht]

end IsaWitness.Std.Exception
end

