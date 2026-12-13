/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! The no-RME profiling-buffer owner and enabled queries return. The owner is EL1 or EL2. -/

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem drawSecurity_ok (l : ChoiceLabel) (s : State) :
    ∃ v, undefined_SecurityState l () s = .ok v s := by
  exact ⟨_, rfl⟩

private theorem featureHaveEl (el : BitVec 2) (s : State) :
    HaveEL el s = .ok (haveEL s.regs el) s := IsaWitness.Std.Regime.haveEL_run el s

private theorem featureEffect {t s : State} (regs : t.regs = s.regs) (f : Feature) :
    IsFeatureImplemented f t = .ok (featureAt s.regs f) t := by rw [feature_run, regs]

omit hMF in
private def assignOwnerEL (ss : SecurityState) : SailM (SecurityState × BitVec 2) := do
  let _owning_el ← (( do (undefined_bitvector_at (← occLabel 585) 2) ) : SailM (BitVec 2) )
  let w__13 ← (( do
    if ((← do
         (HaveEL EL2)) : Bool)
    then
      (do
        if (((bne ss SecurityState.SS_Secure) : Bool) : Bool)
        then (pure true)
        else
          (do
            (IsSecureEL2Enabled ())))
    else (pure false) ) : SailM Bool )
  let owning_el ← (( do
    if (w__13 : Bool)
    then
      (do
        let w__14 ← (( do readReg Register.MDCR_EL2 ) : SailM (BitVec 64) )
        let w__15 : (BitVec 2) :=
          if (((_get_MDCR_EL2_Type_E2PB w__14) == 0b00#2) : Bool)
          then EL2
          else EL1
        (pure ((w__15 : (BitVec 2)))))
    else (pure (EL1)) ) : SailM (BitVec 2) )
  (pure ((ss, owning_el)))

private theorem chooseOwnerEL (ss : SecurityState) (s : State) :
    ∃ el t, assignOwnerEL ss s = .ok (ss, el) t ∧ t.regs = s.regs ∧ (el = EL1 ∨ el = EL2) := by
  let u := bumpState 585 s
  let v := (isSecureEL2Enabled u).2
  have hu : u.regs = s.regs := rfl
  have hv : v.regs = s.regs := isSecureEL2Enabled_regs u
  have hEn : IsSecureEL2Enabled () u = .ok (isSecureEL2Enabled u).1 v := isSecureEL2Enabled_run u
  have hh : HaveEL EL2 u = .ok (haveEL s.regs EL2) u := featureHaveEl EL2 u
  dsimp only [u] at hEn hh
  cases h2 : haveEL s.regs EL2 <;>
    cases hNs : bne ss SecurityState.SS_Secure <;>
      cases se : (isSecureEL2Enabled u).1 <;>
        by_cases hPb : _get_MDCR_EL2_Type_E2PB (s.regs.bank_BitVec_64 .MDCR_EL2) = 0b00#2 <;>
        simp [assignOwnerEL, bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
            PreSail.chooseAt,
          get, getThe, EStateM.get, MonadStateOf.get, pure_apply, hh, hEn, hNs, h2, se,
          PreSail.readReg_apply, hPb, hu, hv, u, v, bump_regs, isSecureEL2Enabled_regs] <;> exact
              ⟨_, _, ⟨rfl, rfl⟩, (by first | rfl | exact hv), by simp⟩

theorem profilingOwner_ok (s : State) (noRme : featureAt s.regs .FEAT_RME = false) :
    ∃ ss el t, ProfilingBufferOwner () s = .ok (ss, el) t ∧ t.regs = s.regs ∧ (el = EL1 ∨ el = EL2)
        := by
  let u := bumpState 583 s
  let v := bumpState 584 u
  have hu : u.regs = s.regs := rfl
  have hv : v.regs = s.regs := rfl
  have hh : HaveEL EL3 u = .ok (haveEL s.regs EL3) u := featureHaveEl EL3 u
  have hR : HaveRME () v = .ok false v := by simp only [HaveRME, feature_run, hv, noRme]
  have hs : SecureOnlyImplementation () u = .ok true u := secureOnly_run u
  obtain ⟨_, hd⟩ := drawSecurity_ok (nextLabel 583 s) u
  cases h3 : haveEL s.regs EL3
  · obtain ⟨el, t, hr, hRegs, he⟩ := chooseOwnerEL .SS_Secure u
    refine ⟨.SS_Secure, el, t, ?_, hRegs.trans hu, he⟩
    simp only [ProfilingBufferOwner, bind, EStateM.bind, occLabel_run, show bumpState 583 s = u from
        rfl,
      hd, hh, h3, Bool.false_eq_true, ite_false, hs, ite_true, pure_apply]
    simpa only [assignOwnerEL, bind, EStateM.bind, occLabel_run, pure_apply] using hr
  · let stateBits : BitVec 3 := 0#1 +++ _get_MDCR_EL3_Type_NSPB (Register.MDCR_EL3.get s.regs)
    let ss := if (Sail.BitVec.extractLsb stateBits 2 1 : BitVec 2) == 0b00#2
      then SecurityState.SS_Secure else SecurityState.SS_NonSecure
    obtain ⟨el, t, hr, hRegs, he⟩ := chooseOwnerEL ss v
    refine ⟨ss, el, t, ?_, hRegs.trans hv, he⟩
    have hNb : (Sail.BitVec.extractLsb stateBits 2 1 : BitVec 2) = 0#2 ∨
      (Sail.BitVec.extractLsb stateBits 2 1 : BitVec 2) = 1#2 := by
      unfold stateBits
      generalize _get_MDCR_EL3_Type_NSPB (Register.MDCR_EL3.get s.regs) = b
      revert b
      decide
    have hv' : bumpState 584 u = v := rfl
    simp only [ProfilingBufferOwner, bind, EStateM.bind, occLabel_run, show bumpState 583 s = u from
        rfl,
      hd, hh, h3, ite_true, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
          EStateM.get,
      MonadStateOf.get, pure_apply, hv', hR, Bool.false_eq_true, ite_false, PreSail.readReg_apply,
          hv]
    simp only [assignOwnerEL, bind, EStateM.bind, occLabel_run] at hr
    obtain hb | hb := hNb <;> simp only [ss, hb, BitVec.reduceBEq, Bool.false_eq_true, ite_true,
                  ite_false] at hr
    all_goals
      dsimp only [stateBits] at hb
      simp only [hb, ss, stateBits, Sail.BitVec.castWidth, BitVec.reduceBEq, Bool.false_eq_true,
        ite_true, ite_false, pure_apply] <;> exact hr


private theorem profilingBufferTail_ok (check : Bool) (out : State) :
    ∃ b, (if check then
      (do
        let enabled ← (do
          let w ← readReg Register.PMBLIMITR_EL1
          pure (_get_PMBLIMITR_EL1_Type_E w == 1#1))
        if enabled then
          (do
            let w ← readReg Register.PMBSR_EL1
            pure (_get_PMBSR_EL1_Type_S w == 0#1))
        else pure false)
      else pure false : SailM Bool) out = .ok b out := by
  cases check
  · exact ⟨false, rfl⟩
  · by_cases h : _get_PMBLIMITR_EL1_Type_E (out.regs.bank_BitVec_64 .PMBLIMITR_EL1) = 1#1
    · exact ⟨_get_PMBSR_EL1_Type_S (out.regs.bank_BitVec_64 .PMBSR_EL1) == 0#1, by
        simp [bind, EStateM.bind, PreSail.readReg_apply, pure_apply, h]⟩
    · exact ⟨false, by simp [bind, EStateM.bind, PreSail.readReg_apply, pure_apply, h]⟩

theorem profilingBuffer_ok (s : State) (noRme : featureAt s.regs .FEAT_RME = false) :
    ∃ b t, ProfilingBufferEnabled () s = .ok b t ∧ t.regs = s.regs := by
  let u := bumpState 587 (bumpState 586 s)
  obtain ⟨_, hd⟩ := drawSecurity_ok (nextLabel 587 (bumpState 586 s)) u
  have hu : u.regs = s.regs := rfl
  have hFeat : HaveStatisticalProfiling () u = .ok (featureAt s.regs .FEAT_SPE) u := featureEffect
      hu _
  cases hSpe : featureAt s.regs .FEAT_SPE
  · refine ⟨false, u, ?_, hu⟩
    simp [ProfilingBufferEnabled, bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, EStateM.get, MonadStateOf.get, pure_apply, hd, hFeat, hSpe,
      show bumpState 587 (bumpState 586 s) = u from rfl]
  · obtain ⟨ss, own, v, hOwn, hv, hCases⟩ := profilingOwner_ok u (hu ▸ noRme)
    let w := bumpState 589 (bumpState 588 v)
    have hw : w.regs = s.regs := hv.trans hu
    have hR : HaveRME () (bumpState 588 v) = .ok false (bumpState 588 v) := by
      simp only [HaveRME, feature_run, bump_regs, hv, hu, noRme]
    have hne : own ≠ EL0 := by rcases hCases with rfl | rfl <;> decide
    let out := (elUsing own w).2
    have hEl : ELUsingAArch32 own w = .ok (elUsing own w).1 out := elUsing_run own w hne
    have ho : out.regs = s.regs := (elUsing_regs own w).trans hw
    suffices ∃ b, ProfilingBufferEnabled () s = .ok b out by
      obtain ⟨b, hr⟩ := this
      exact ⟨b, out, hr, ho⟩
    simp only [ProfilingBufferEnabled, bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at,
      PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, EStateM.get, MonadStateOf.get,
          pure_apply,
      show bumpState 587 (bumpState 586 s) = u from rfl, hd, hFeat, hSpe, Bool.not_true,
          Bool.false_eq_true,
      ite_false, hOwn, hR, PreSail.readReg_apply, show bumpState 589 (bumpState 588 v) = w from rfl,
          hEl]
    cases ss <;> exact profilingBufferTail_ok _ out

end IsaWitness.Std.Exception

