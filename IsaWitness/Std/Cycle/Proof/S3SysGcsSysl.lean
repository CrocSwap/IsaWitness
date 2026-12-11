/-
af2 (pipeline lane), old-tree experiment. Concept: the SYSL dispatch `AArch64_SysInstrWithResult` at EL0
(`Call.sys (.instrR ..)`, sysCalls group G-C): GCSSS2 / GCSPOPM end by `EndOfInstruction ()` when GCS is off
(`SCR_EL3.GCSEn = 0`, from `GapCtx` in the fresh tree via `gcsEn_zero_of_gapCtx`), every other encoding is the
unallocated access (`unallocAny_ps`, needs the IMPDEF scope from `SysScope`).

The two GCS bodies first build GCS access descriptors (`CreateAccDescGCS` -> `NewAccDesc .AccessType_GCS`), so the
early end is at a bumped state with the same regs / mem / tags. `genMpamGCS_run` is `genMpamGPR_run`
(Memory/MpamEL0) with the access type `GCS`: `GenMPAMatEL` only distinguishes `NV2` / `IFETCH` / `IC` / `SME`.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
public import IsaWitness.Std.Cycle.Proof.S3SysUnalloc
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import all IsaWitness.Std.Cycle.Proof.S3SysOpsWBase
import all IsaWitness.Std.Cycle.Proof.S3SysUnalloc
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Mem

noncomputable section

theorem genMpamGCS_run (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
    (s : State) (hs : s.regs = r) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMatEL .AccessType_GCS EL0 s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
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
      ((liftM (readReg reg) : SailME MPAMinfo α) : SailM (Except (Sail.Error exception ⊕ MPAMinfo) α)) t =
        .ok (.ok (reg.get s.regs)) t := fun reg t h => by rw [lift_read, h]
  have hfin : ∀ (st : State) (v : MPAMinfo), v = mpamGPR0 s.regs → st = skipState (mpamGPR0Sites s.regs) s →
      (EStateM.Result.ok v st : EStateM.Result (Sail.Error exception) State MPAMinfo) =
        .ok (mpamGPR0 s.regs) (skipState (mpamGPR0Sites s.regs) s) := by
    intro st v h1 h2; rw [h1, h2]
  have hleaf : (sdefltOn s.regs && sdeflt s.regs) = false → defaultFirst s.regs = false →
      PreSail.PreSailME.run (do
        let w41 ← (liftM (MPAMisEnabled ()) : SailME MPAMinfo Bool)
        if (!w41) = true then liftM (DefaultMPAMinfo (p2 s.regs))
        else liftM (genMPAM EL0 false false (p2 s.regs))) t2 =
      .ok (mpamGPR0 s.regs) (skipState (mpamGPR0Sites s.regs) s) := by
    intro hsd hA
    refine (runME_bind_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t2 ht2))).trans ?_
    by_cases hE : mpamEnabled s.regs = true
    · rw [if_neg (by simp [hE]), runME_lift_ok (genMpam_run s.regs h32 h64 _ t2 ht2)]
      apply hfin
      · simp [mpamGPR0, hA, hsd, hE]
      · simp [mpamGPR0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
    · rw [if_pos (by simpa using hE), runME_lift_ok (default_run _ _)]
      apply hfin
      · simp [mpamGPR0, hA, hsd, hE]
      · simp [mpamGPR0Sites, hA, hsd, hE, t2, t1, s1, skipState_append]
  unfold GenMPAMatEL SailME.run
  refine (runME_bind_ok (t' := s1)
    (a := oracleChoiceSource.chooseAt (.bitvector 2) (nextLabel 768 s) s1.choiceState) ?_).trans ?_
  · exact (bindME_ok (lift_ok _ _ _ _ (occLabel_run 768 s))).trans (lift_ok _ _ _ _ rfl)
  try dsimp only
  refine (runME_bind_ok (lift_ok _ _ _ _ hsec)).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := defaultFirst s.regs) (t' := t1) ?_).trans ?_
  · by_cases hp : (PARTIDspaceFromSS (security0 s.regs) == PARTIDspaceType.PIdSpace_NonSecure) = true
    · refine (ite_apply_pos _ _ _ hp).trans ?_
      refine (bindME_ok (lift_ok _ _ _ _ (mpamEnabled_run s.regs t1 ht1))).trans ?_
      rw [show defaultFirst s.regs = !mpamEnabled s.regs by simp [defaultFirst, p0, hp]]; rfl
    · refine (ite_apply_neg _ _ _ hp).trans ?_
      rw [show defaultFirst s.regs = false by simp [defaultFirst, p0, hp]]; rfl
  try dsimp only
  by_cases hA : defaultFirst s.regs = true
  · rw [if_pos hA, runME_lift_ok (default_run _ _)]
    apply hfin
    · simp [mpamGPR0, hA, p0]
    · simp [mpamGPR0Sites, hA, t1, s1, skipState_append]
  rw [if_neg hA]
  refine (runME_bind_ok (lift_ok _ _ _ _ (usingAArch32_run t1 (by rw [ht1]; exact hn) (by rw [ht1]; exact h64)))).trans ?_
  try dsimp only
  refine (runME_bind_ok (a := (EL0, true)) (t' := t1) ?_).trans ?_
  · exact (ite_apply_neg _ _ _ (by decide)).trans rfl
  try dsimp only
  refine (runME_bind_ok (a := (false, false)) (t' := t1) rfl).trans ?_
  try dsimp only
  rw [if_neg (by decide)]
  refine (runME_bind_ok (a := altOn s.regs) (t' := t1) ?_).trans ?_
  · refine (bindME_ok (lift_ok _ _ _ _ (show HaveRME () t1 = _ from LF _ t1 ht1))).trans ?_
    by_cases hR : featureAt s.regs .FEAT_RME = true
    · refine (ite_apply_pos _ _ _ hR).trans ?_
      refine (bindME_ok (LR _ t1 ht1)).trans ?_
      rw [show altOn s.regs = (_get_MPAMIDR_EL1_Type_HAS_ALTSP (mpamidr s.regs) == 1#1) by simp [altOn, hR]]; rfl
    · refine (ite_apply_neg _ _ _ hR).trans ?_
      rw [show altOn s.regs = false by simp [altOn, hR]]; rfl
  try dsimp only
  refine (runME_bind_ok (a := p1 s.regs) (t' := t2) ?_).trans ?_
  · by_cases hal : altOn s.regs = true
    · refine (ite_apply_pos _ _ _ hal).trans ?_
      refine (lift_ok _ _ _ _ (altSpace0_run s.regs h32 h64 t1 ht1 _ (security0_ne_root _) _)).trans ?_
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
      refine (bindME_ok (lift_ok _ _ _ _ (show HaveMPAMv1p1Ext () t2 = _ from LF _ t2 ht2))).trans ?_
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
  · rw [if_pos hS]
    by_cases hD : sdeflt s.regs = true
    · refine (runME_bind_inr (v := defaultInfo (p2 s.regs)) (t' := bumpState 746 t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        refine (ite_apply_pos _ _ _ hD).trans ?_
        refine (bindME_ok (lift_ok _ _ _ _ (default_run _ _))).trans ?_
        rfl
      apply hfin
      · simp [mpamGPR0, hA', hS, hD]
      · simp [mpamGPR0Sites, hA', hS, hD, t2, t1, s1, skipState_append]
    · refine (runME_bind_ok (a := ()) (t' := t2) ?_).trans ?_
      · refine (bindME_ok (a := sdeflt s.regs) (t' := t2) ?_).trans ?_
        · exact (bindME_ok (lift_ok _ _ _ _ (mpam3_run s.regs t2 ht2))).trans rfl
        exact (ite_apply_neg _ _ _ hD).trans rfl
      exact hleaf (by simp [hD]) hA'
  · rw [if_neg hS]
    exact hleaf (by simp [hS]) hA'



theorem genMpamCurGCS_run (r : Regs) (s : State) (hs : s.regs = r) (h0 : r.PSTATE.EL = EL0)
    (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL .AccessType_GCS s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
  subst hs
  unfold GenMPAMcurEL
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s) rfl).trans ?_
  show GenMPAMatEL _ s.regs.PSTATE.EL s = _
  rw [h0]
  exact genMpamGCS_run s.regs h32 h64 s rfl hv hn

/-- `NewAccDesc .AccessType_GCS` at EL0: ok, at a bumped state (same regs, mem, tags). -/
theorem newAccDescGCS_run (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad, NewAccDesc .AccessType_GCS s = .ok ad (skipState (accSites s.regs) (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (security0Sites s.regs) s1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, bump_regs]
  apply Exists.intro
  unfold NewAccDesc
  simp only [bind_assoc]
  refine (bind_okS (occLabel_run 769 s)).trans ?_
  refine (bind_okS (adDraw_eq s)).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans ?_
  refine (bind_okS (securityStateAtEL_run' _ h0 s1 h32 hv)).trans ?_
  refine (bind_okS (genMpamCurGCS_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  simp only [accSites, skipState_append, pure, EStateM.pure]
  rfl

theorem skipState_mem' (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
theorem skipState_tags' (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

/-- `CreateAccDescGCS` at EL0: ok at a state with the same regs, mem and tags. -/
theorem createAccDescGCS_same (el : BitVec 2) (op : MemOp) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad t, CreateAccDescGCS el op s = .ok ad t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨ad, h⟩ := newAccDescGCS_run s h0 h32 h64 hv hn
  let t := skipState (accSites s.regs) (bumpState 769 s)
  have hrun : ∃ ad', CreateAccDescGCS el op s = .ok ad' t := by
    apply Exists.intro
    unfold CreateAccDescGCS
    exact (bind_okS h).trans rfl
  obtain ⟨ad', hrun⟩ := hrun
  exact ⟨ad', t, hrun, by simp only [t, skipState_regs]; rfl, (skipState_mem' _ _).trans rfl, (skipState_tags' _ _).trans rfl⟩

end

end IsaWitness.Std.Mem

namespace IsaWitness.Std.Cycle.Proof.SysOpsW
set_option autoImplicit false

public section

open IsaWitness.Std IsaWitness.Std.UserView

variable {W : Footprint} {sX : State}

private theorem execInvW_same' {s t : State} (hs : ExecInvW W sX s) (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) : ExecInvW W sX t := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hs
  obtain ⟨hE, hA⟩ := execInv_iff.1 hEI
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_same hr hm ht hE, by rw [hr]; exact hA⟩, by rw [hr]; exact hres⟩

/-- The access-descriptor step of the GCS bodies at a strong EL0 state. -/
private theorem accGCS_step (el : BitVec 2) (op : MemOp) {s : State} (hs : ExecInvW W sX s) :
    ∃ ad t, CreateAccDescGCS el op s = .ok ad t ∧ ExecInvW W sX t := by
  have u := userCtx_of_strong hs.1.1
  obtain ⟨ad, t, h, hr, hm, ht⟩ :=
    Mem.createAccDescGCS_same el op s u.el0 u.noAArch32Above u.aa64el0 u.securityEncoding u.aarch64
  exact ⟨ad, t, h, execInvW_same' hs hr hm ht⟩

/-- **GCSPOPM at EL0** (GCS off): the descriptor, then `EndOfInstruction`. -/
theorem opsWr.gcspopm (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (GCSPOPM_SysInstrWithResult_785f34ad5cd557fe el op0 op1 crn op2 crm t s) := fun s hs => by
  have hel := el0_beq (el0_of_strong hs)
  obtain ⟨ad, s2, hAd, hs2⟩ := accGCS_step (W := W) (Register.PSTATE.get s.regs).EL .MemOp_LOAD hs
  have hel2 : (Register.PSTATE.get s2.regs).EL = EL0 := el0_of_strong hs2
  have heq : GCSPOPM_SysInstrWithResult_785f34ad5cd557fe el op0 op1 crn op2 crm t s =
      .error (.User (.Error_ExceptionTaken ())) s2 := by
    unfold GCSPOPM_SysInstrWithResult_785f34ad5cd557fe
    refine (bind_ok rfl).trans ?_
    refine (Mem.ite_apply_pos _ _ _ (show ((Register.PSTATE.get s.regs).EL == EL0) = true from hel)).trans ?_
    refine bind_err ?_
    unfold ArmFull.Functions.GCSPOPM
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' hAd).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok (by rw [hel2]; exact gcsEnabled_el0_at hs2 hg)).trans ?_
    exact bind_err rfl
  rw [heq]; exact runOK2_eoi hs2

/-- **GCSSS2 at EL0** (GCS off): the outgoing-pointer draw, two descriptors, then `EndOfInstruction`. -/
theorem opsWr.gcsss2 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
    (t : Int) (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf el op0 op1 crn op2 crm t s) := fun s hs => by
  have hel := el0_beq (el0_of_strong hs)
  obtain ⟨v1, hv1⟩ : ∃ v, (do undefined_bitvector_at (← occLabel 1761) 64 : SailM (BitVec 64)) s =
      .ok v (bumpState 1761 s) := ⟨_, rfl⟩
  have hs1 : ExecInvW W sX (bumpState 1761 s) := execInvW_same' hs rfl rfl rfl
  have hel1 : (Register.PSTATE.get (bumpState 1761 s).regs).EL = (Register.PSTATE.get s.regs).EL := rfl
  obtain ⟨a1, s2, h1, hs2⟩ := accGCS_step (W := W) (Register.PSTATE.get s.regs).EL .MemOp_LOAD hs1
  obtain ⟨a2, s3, h2, hs3⟩ := accGCS_step (W := W) (Register.PSTATE.get s2.regs).EL .MemOp_STORE hs2
  have hel3 : (Register.PSTATE.get s3.regs).EL = EL0 := el0_of_strong hs3
  have heq : GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf el op0 op1 crn op2 crm t s =
      .error (.User (.Error_ExceptionTaken ())) s3 := by
    unfold GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf
    refine (bind_ok rfl).trans ?_
    refine (Mem.ite_apply_pos _ _ _ (show ((Register.PSTATE.get s.regs).EL == EL0) = true from hel)).trans ?_
    refine bind_err ?_
    unfold ArmFull.Functions.GCSSS2
    refine (bind_ok' hv1).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' h1).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok' h2).trans ?_
    refine (bind_ok rfl).trans ?_
    refine (bind_ok (by rw [hel3]; exact gcsEnabled_el0_at hs3 hg)).trans ?_
    exact bind_err rfl
  rw [heq]; exact runOK2_eoi hs3

/-- **`AArch64_SysInstrWithResult` (SYSL) at EL0, call level** (Gap 11 `instrR` branch). -/
theorem sysInstrR_call (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hg : _get_SCR_EL3_Type_GCSEn (sX.regs.bank_BitVec_64 Bank_BitVec_64.SCR_EL3) = 0#1)
    (op0 op1 crn crm op2 t : Int)
    (himp : ((integer_subrange op0 1 0 == 0b01#2 || integer_subrange op0 1 0 == 0b11#2) &&
      (integer_subrange crn 3 0 == 0b1011#4 || integer_subrange crn 3 0 == 0b1111#4)) = false) :
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (CallTaken W sX)
      (AArch64_SysInstrWithResult op0 op1 crn crm op2 t s) := fun s hs => by
  unfold AArch64_SysInstrWithResult
  refine runOK2_bind_ok' rfl ?_
  unfold AArch64_AutoGen_SysInstrWithResult
  refine e_ite (opsWr.gcsss2 _ _ _ _ _ _ t hg) ?_ s hs
  refine e_ite (opsWr.gcspopm _ _ _ _ _ _ t hg) ?_
  exact e_of_ps (unallocAny_ps hW ha64 _ _ _ _ _ false t himp)

end

end IsaWitness.Std.Cycle.Proof.SysOpsW
