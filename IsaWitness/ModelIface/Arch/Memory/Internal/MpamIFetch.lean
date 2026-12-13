/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.MpamIFetch
import IsaWitness.ModelIface.Arch.Memory.Defs.MpamIFetch

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Instruction fetch selects the PARTID_I and PMG_I fields. The EL0 MPAM
configuration and occurrence accounting are otherwise the data-access path. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Mem
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
include h32 h64 in
theorem getPartidI_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    getMPAM_PARTID el true false s = .ok (partidIOf el r) (skipState (el2Sites r) (bumpState 763 s))
        := by
  subst hs
  have he := el2_run (bumpState 763 s).regs h32 h64 (bumpState 763 s) rfl
  rcases hel with rfl | rfl <;>
    simp [getMPAM_PARTID, partidIOf, bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, he, pure, EStateM.pure,
          PreSail.readReg_apply,
      mpam1_run _ _ (skipState_regs _ _), bump_regs, skipState_regs, EL0, EL1]

include h32 h64 in
theorem getPmgI_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    getMPAM_PMG el true false s = .ok (pmgIOf el r) (skipState (el2Sites r) (bumpState 764 s)) := by
  subst hs
  have he := el2_run (bumpState 764 s).regs h32 h64 (bumpState 764 s) rfl
  rcases hel with rfl | rfl <;>
    simp [getMPAM_PMG, pmgIOf, bind, EStateM.bind, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, he, pure, EStateM.pure,
          PreSail.readReg_apply,
      mpam1_run _ _ (skipState_regs _ _), bump_regs, skipState_regs, EL0, EL1]


include h32 h64 in
theorem genPartidI_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (s : State) (hs : s.regs = r) :
    genPARTID el true false s = .ok (genPartidI el r) (skipState (genPartidISites el r) s) := by
  subst hs
  have hg := getPartidI_run s.regs h32 h64 el hel s rfl
  have hv := isVirtual_run s.regs h32 h64 el hel (skipState (el2Sites s.regs) (bumpState 763 s))
      (skipState_regs _ _)
  have hm := mapV_run s.regs (partidIOf el s.regs)
    (skipState (isVirtualSites s.regs) (skipState (el2Sites s.regs) (bumpState 763 s))) (by
        simp [skipState_regs, bump_regs])
  unfold genPARTID genPartidI genPartidISites
  by_cases hp : (BitVec.toNat (partidIOf el s.regs)) > (BitVec.toNat
      (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr s.regs))) <;>
  cases hi : isVirtual el s.regs <;>
    simp_all [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        skipState_regs,
      bump_regs, skipState_append, mpamidr] <;>
    (split <;> simp_all [skipState_append])

include h32 h64 in
theorem genPmgI_run (el : BitVec 2) (hel : el = EL0 ∨ el = EL1) (perr : Bool) (s : State) (hs :
    s.regs = r) :
    genPMG el true false perr s = .ok (genPmgI el perr r) (skipState (genPmgISites perr r) s) := by
  subst hs
  have hg := getPmgI_run s.regs h32 h64 el hel s rfl
  unfold genPMG genPmgI genPmgISites
  cases perr <;>
    simp_all [bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        skipState_regs,
      bump_regs, skipState_append, mpamidr]

include h32 h64 in
theorem genMpamI_run (p : PARTIDspaceType) (s : State) (hs : s.regs = r) :
    genMPAM EL0 true false p s = .ok (genMpamI0 r p) (skipState (genMpamI0Sites r) s) := by
  subst hs
  let s3 := bumpState 767 (bumpState 766 (bumpState 765 s))
  let s4 := skipState (el2Sites s.regs) s3
  have he := el2_run s.regs h32 h64 s3 rfl
  unfold genMPAM
  refine (bind_okS (s' := bumpState 765 s) rfl).trans ?_
  refine (bind_okS (s' := bumpState 766 (bumpState 765 s)) rfl).trans ?_
  refine (bind_okS (s' := s3) rfl).trans ?_
  refine (bind_okS (s' := s4) (a := gstplk s.regs) ?_).trans ?_
  · cases ha : el2At s.regs <;>
    by_cases hk : _get_MPAMHCR_EL2_Type_GSTAPP_PLK (mpamhcr s.regs) = 1#1 <;>
    by_cases ht : _get_HCR_EL2_Type_TGE (hcr2 s.regs) = 0#1 <;>
      simp_all [s4, s3, gstplk, skipState_regs, bump_regs, bind, EStateM.bind,
          PreSail.readReg_apply, pure, EStateM.pure, sail_ite_apply,
        mpamhcr, hcr2, show (EL0 == EL0) = true by decide] <;> rfl
  · refine (bind_okS (genPartidI_run s.regs h32 h64 (effEL s.regs) (effEL_cases _) s4
      (by simp [s4, s3, skipState_regs, bump_regs]))).trans ?_
    refine (bind_okS (genPmgI_run s.regs h32 h64 (effEL s.regs) (effEL_cases _) _ _
      (by simp [s4, s3, skipState_regs, bump_regs]))).trans ?_
    simp only [genMpamI0, genMpamI0Sites, skipState_append, skipState_cons, skipState_nil']
    rfl



include h32 h64 in
/-- `GenMPAMatEL` for a instruction fetch at EL0, on a state whose security encoding is valid and
that runs
in AArch64. -/
theorem genMpamIFetch_run (s : State) (hs : s.regs = r) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMatEL .AccessType_IFETCH EL0 s = .ok (mpamIFetch0 r) (skipState (mpamIFetch0Sites r) s) :=
        by
  subst hs
  let s1 := bumpState 768 s
  let t1 := skipState (security0Sites s.regs) s1
  let t2 := skipState (p1Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  have hsec : SecurityStateAtEL EL0 s1 = .ok (security0 s.regs) t1 := by
    rw [securityStateAtEL0_run s1 h32 hv, security0State_eq s1 h32]; rfl
  have LF : ∀ (f : Feature) (t : State), t.regs = s.regs →
      IsFeatureImplemented f t = .ok (featureAt s.regs f) t := fun f t h => by rw [feature_run, h]
  have LR : ∀ {α : Type} (reg : RegisterRef Regs α) (t : State), t.regs = s.regs →
      ((liftM (readReg reg) : SailME MPAMinfo α) : SailM (Except (Sail.Error exception ⊕ MPAMinfo)
          α)) t =
        .ok (.ok (reg.get s.regs)) t := fun reg t h => by rw [lift_read, h]
  have hfin : ∀ (st : State) (v : MPAMinfo), v = mpamIFetch0 s.regs → st = skipState
      (mpamIFetch0Sites s.regs) s →
      (EStateM.Result.ok v st : EStateM.Result (Sail.Error exception) State MPAMinfo) =
        .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) s) := by
    intro st v h1 h2; rw [h1, h2]
  have hleaf : (sdefltOn s.regs && sdeflt s.regs) = false → defaultFirst s.regs = false →
      PreSail.PreSailME.run (do
        let w41 ← (liftM (MPAMisEnabled ()) : SailME MPAMinfo Bool)
        if (!w41) = true then liftM (DefaultMPAMinfo (p2 s.regs))
        else liftM (genMPAM EL0 true false (p2 s.regs))) t2 =
      .ok (mpamIFetch0 s.regs) (skipState (mpamIFetch0Sites s.regs) s) := by
    intro hsd hA
    refine (runME_bind_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t2 ht2))).trans ?_
    by_cases hE : mpamEnabled s.regs = true
    · rw [ite_eq_right (by simp [hE]), runME_lift_ok (genMpamI_run s.regs h32 h64 _ t2 ht2)]
      apply hfin
      · simp [mpamIFetch0, hA, hsd, hE]
      · simp [mpamIFetch0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
    · rw [ite_eq_left (by simpa using hE), runME_lift_ok (default_run _ _)]
      apply hfin
      · simp [mpamIFetch0, hA, hsd, hE]
      · simp [mpamIFetch0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
  unfold GenMPAMatEL SailME.run
  refine (runME_bind_ok (t' := s1)
    (a := oracleChoiceSource.chooseAt (.bitvector 2) (nextLabel 768 s) s1.choiceState) ?_).trans ?_
  · exact (bindME_ok (lift_ok _ _ _ _ (occLabel_run 768 s))).trans (lift_ok _ _ _ _ rfl)
  try dsimp only
  refine (runME_bind_ok (lift_ok _ _ _ _ hsec)).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := defaultFirst s.regs) (t' := t1) ?_).trans ?_
  · by_cases hp : (PARTIDspaceFromSS (security0 s.regs) == PARTIDspaceType.PIdSpace_NonSecure) =
      true
    · refine (ite_apply_pos _ _ _ hp).trans ?_
      refine (bindME_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t1 ht1))).trans ?_
      rw [show defaultFirst s.regs = !mpamEnabled s.regs by simp [defaultFirst, p0, hp]]; rfl
    · refine (ite_apply_neg _ _ _ hp).trans ?_
      rw [show defaultFirst s.regs = false by simp [defaultFirst, p0, hp]]; rfl
  try dsimp only
  by_cases hA : defaultFirst s.regs = true
  · rw [ite_eq_left hA, runME_lift_ok (default_run _ _)]
    apply hfin
    · simp [mpamIFetch0, hA, p0]
    · simp [mpamIFetch0Sites, hA, t1, s1, skipState_append]
  rw [ite_eq_right hA]
  refine (runME_bind_ok (lift_ok _ _ _ _ (usingAArch32_run t1 (by rw [ht1]; exact hn) (by
      rw [ht1]; exact h64)))).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := (EL0, true)) (t' := t1) ?_).trans ?_
  · exact (ite_apply_neg _ _ _ (by decide)).trans rfl
  try dsimp only
  refine (runME_bind_ok (a := (true, false)) (t' := t1) rfl).trans ?_
  try dsimp only
  rw [ite_eq_right (by decide)]
  refine (runME_bind_ok (a := altOn s.regs) (t' := t1) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveRME () t1 = _ from LF _ t1 ht1))).trans ?_
    by_cases hR : featureAt s.regs .FEAT_RME = true
    · refine (ite_apply_pos _ _ _ hR).trans ?_
      refine (bindME_ok (LR _ t1 ht1)).trans ?_
      rw [show altOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_ALTSP (mpamidr s.regs) == 1#1) by
          simp [altOn, hR]]; rfl
    · refine (ite_apply_neg _ _ _ hR).trans ?_
      rw [show altOn s.regs = false by simp [altOn, hR]]; rfl
  try dsimp only
  refine (runME_bind_ok (a := p1 s.regs) (t' := t2) ?_).trans ?_
  · by_cases hal : altOn s.regs = true
    · refine (ite_apply_pos _ _ _ hal).trans ?_
      refine (lift_ok _ _ _ _ (altSpace0_run s.regs h32 h64 t1 ht1 _ (security0_ne_root _) _)).trans
          ?_
      simp [p1, p1Sites, hal, t2, p0]
    · refine (ite_apply_neg _ _ _ hal).trans ?_
      simp [p1, p1Sites, hal, t2, p0]; rfl
  try dsimp only
  refine (runME_bind_ok (a := forceOn s.regs) (t' := t2) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv0p1Ext () t2 = _ from LF _ t2 ht2))).trans ?_
    by_cases hF : featureAt s.regs .FEAT_MPAMv0p1 = true
    · refine (ite_apply_pos _ _ _ hF).trans ?_
      refine (bindME_ok (LR _ t2 ht2)).trans ?_
      rw [show forceOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_FORCE_NS (mpamidr s.regs) == 1#1) by
        simp [forceOn, hF]]; rfl
    · refine (ite_apply_neg _ _ _ hF).trans ?_
      rw [show forceOn s.regs = false by simp [forceOn, hF]]; rfl
  try dsimp only
  refine (runME_bind_ok (a := p2 s.regs) (t' := t2) ?_).trans ?_
  · by_cases hfo : forceOn s.regs = true
    · refine (ite_apply_pos _ _ _ hfo).trans ?_
      refine (bindME_ok (a := (_get_MPAM3_EL3_Type_FORCE_NS (mpam3 s.regs) == 1#1 &&
          security0 s.regs == SecurityState.SS_Secure)) (t' := t2) ?_).trans ?_
      · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
      simp only [p2, hfo, ↓reduceIte]; rfl
    · refine (ite_apply_neg _ _ _ hfo).trans ?_
      simp only [p2, hfo, ↓reduceIte, Bool.false_eq_true]; rfl
  try dsimp only
  refine (runME_bind_ok (a := sdefltOn s.regs) (t' := t2) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv0p1Ext () t2 = _ from LF _ t2 ht2))).trans ?_
    try dsimp only
    by_cases hF : featureAt s.regs .FEAT_MPAMv0p1 = true
    · refine (ite_apply_pos _ _ _ hF).trans ?_
      refine (bindME_ok (a := true) (t' := t2) rfl).trans ?_
      refine (ite_apply_pos _ _ _ rfl).trans ?_
      refine (bindME_ok (LR _ t2 ht2)).trans ?_
      rw [show sdefltOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_SDEFLT (mpamidr s.regs) == 1#1) by
        simp [sdefltOn, hF]]; rfl
    · refine (ite_apply_neg _ _ _ hF).trans ?_
      refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv1p1Ext () t2 = _ from LF _ t2 ht2))).trans
          ?_
      by_cases hF1 : featureAt s.regs .FEAT_MPAMv1p1 = true
      · refine (ite_apply_pos _ _ _ hF1).trans ?_
        refine (bindME_ok (LR _ t2 ht2)).trans ?_
        rw [show sdefltOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_SDEFLT (mpamidr s.regs) == 1#1) by
          simp [sdefltOn, hF, hF1]]; rfl
      · refine (ite_apply_neg _ _ _ hF1).trans ?_
        rw [show sdefltOn s.regs = false by simp [sdefltOn, hF, hF1]]; rfl
  try dsimp only
  have hA' : defaultFirst s.regs = false := by simpa using hA
  by_cases hS : sdefltOn s.regs = true
  · rw [ite_eq_left hS]
    by_cases hD : sdeflt s.regs = true
    · refine (runME_bind_inr (v := defaultInfo (p2 s.regs)) (t' := bumpState 746 t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        refine (ite_apply_pos _ _ _ hD).trans ?_
        refine (bindME_ok (lift_ok _ _ _ _ (default_run _ _))).trans ?_
        rfl
      apply hfin
      · simp [mpamIFetch0, hA', hS, hD]
      · simp [mpamIFetch0Sites, hA', hS, hD, t2, t1, s1, skipState_append]
    · refine (runME_bind_ok (a := ()) (t' := t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        exact (ite_apply_neg _ _ _ hD).trans rfl
      exact hleaf (by simp [hD]) hA'
  · rw [ite_eq_right hS]
    exact hleaf (by simp [hS]) hA'



end IsaWitness.Std.Mem
end
