/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Defs
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.DcVa.Translate
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises
import all IsaWitness.Std.Cycle.Proof.S3SysCalls
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import IsaWitness.Std.Cycle.Proof.S3PartTaken

/-!
# DC ZVA at EL0 (decision 264): the zeroing leaf under the DCZero translation contract and the block store frame

`DC_ZVA_SysOpsWrite` at a strong EL0 state: the EL0 / VHE / fine-grained trap gates (each a system access trap),
then `AArch64_MemZero (X[t]) Data`: the `DCZID_EL0` block size (its assert holds by `ZeroBlockWellFormed`), the
`DCZero` access descriptor (built here, `createAccDescDCZero_same`), one translation of the aligned block
(`DcZeroTranslateContract`: an ok non-faulting result keeps the invariant, a fault is the data abort), then one
byte store per byte of the block (`ZvaStoreFrame`: every byte lies off the model's UART page and in the page of an
ok non-fetch write translation from the instruction start, so the store keeps `TakenInv`). With FEAT_MTE2 and
FEAT_TME absent the tag and transactional paths are not taken.

The two premises are named (decision 264, mirroring decision 194) until plan item 2.6a extends `Translate.InScope`
to the DC / IC / DCZero access types. `genMpamDCZero_run` .. `newAccDescDCZero_run` are the GCS lemmas of
`S3SysGcsSysl` at the access type `DCZero` (`GenMPAMatEL` distinguishes only NV2 / IFETCH / IC / SME / ASIMD / SVE).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.Mem
set_option autoImplicit false
set_option linter.unusedSimpArgs false

public section
noncomputable section

theorem genMpamDCZero_run (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
    (s : State) (hs : s.regs = r) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMatEL .AccessType_DCZero EL0 s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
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



theorem genMpamCurDCZero_run (r : Regs) (s : State) (hs : s.regs = r) (h0 : r.PSTATE.EL = EL0)
    (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    GenMPAMcurEL .AccessType_DCZero s = .ok (mpamGPR0 r) (skipState (mpamGPR0Sites r) s) := by
  subst hs
  unfold GenMPAMcurEL
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s) rfl).trans ?_
  show GenMPAMatEL _ s.regs.PSTATE.EL s = _
  rw [h0]
  exact genMpamDCZero_run s.regs h32 h64 s rfl hv hn

/-- `NewAccDesc .AccessType_DCZero` at EL0: ok, at a bumped state (same regs, mem, tags). -/
theorem newAccDescDCZero_run (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) :
    ∃ ad, NewAccDesc .AccessType_DCZero s = .ok ad (skipState (accSites s.regs) (bumpState 769 s)) := by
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
  refine (bind_okS (genMpamCurDCZero_run s.regs t1 ht1 h0 h32 h64 hv hn)).trans ?_
  simp only [accSites, skipState_append, pure, EStateM.pure]
  rfl

theorem skipState_mem_dz (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)
theorem skipState_tags_dz (ks : List Nat) (s : State) : (skipState ks s).tags = s.tags := by
  induction ks generalizing s with | nil => rfl | cons k ks ih => exact ih (bumpState k s)

/-- `CreateAccDescDCZero` at EL0 (FEAT_TME absent): ok at a state with the same regs, mem and tags. -/
theorem createAccDescDCZero_same (ta tc : Bool) (s : State)
    (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (hv : SecurityEncodingValid s.regs) (hn : s.regs.PSTATE.nRW = 0#1) (htme : featureAt s.regs .FEAT_TME = false) :
    ∃ ad t, CreateAccDescDCZero ta tc s = .ok ad t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨ad, h⟩ := newAccDescDCZero_run s h0 h32 h64 hv hn
  let t := skipState (accSites s.regs) (bumpState 769 s)
  have htr : t.regs = s.regs := by simp only [t, skipState_regs]; rfl
  have hT : HaveTME () t = .ok false t := by rw [HaveTME, feature_run, htr, htme]
  have hrun : ∃ ad', CreateAccDescDCZero ta tc s = .ok ad' t := by
    unfold CreateAccDescDCZero
    rw [bind_okS h]
    simp only [bind, EStateM.bind, show HaveTME () (skipState (accSites s.regs) (bumpState 769 s)) =
      .ok false (skipState (accSites s.regs) (bumpState 769 s)) from hT, Bool.false_eq_true, ↓reduceIte, pure,
      EStateM.pure]
    exact ⟨_, rfl⟩
  obtain ⟨ad', hrun⟩ := hrun
  exact ⟨ad', t, hrun, htr, (skipState_mem_dz _ _).trans rfl, (skipState_tags_dz _ _).trans rfl⟩

end
end

end IsaWitness.Std.Mem

namespace IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

public section

/-- The DC ZVA block size in bytes, `4 * 2 ^ DCZID_EL0.BS`, as `AArch64_MemZero` computes it. -/
@[expose] def zvaSize (r : Regs) : Nat :=
  Sail.Int.toNatChecked ((4 *i (2 ^i (BitVec.toNat (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r))))))

/-- `acc` is the DC ZVA data access descriptor built from the registers `r`: a result of the model's
`CreateAccDescDCZero false true` (tag access off, tag checked: the `Data` cache type) at a state with those
registers. -/
@[expose] def DcZeroDesc (r : Regs) (acc : AccessDescriptor) : Prop :=
  ∃ s0 t0 : State, s0.regs = r ∧ CreateAccDescDCZero false true s0 = .ok acc t0

/-- **The DCZero translation contract** (decision 264, the DCZero clause beside `DcTranslateContract`'s DC and IC
clauses): from every strong call state `u`, every outcome of translating a VA with the DC ZVA descriptor built from
`u`'s registers satisfies `DcTranslateOutcome`. Named premise until plan item 2.6a extends `Translate.InScope.kind`
to the DC / IC / DCZero access types. -/
@[expose] def DcZeroTranslateContract (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (va : BitVec 64) (size : Int) (u : State), ExecInvW W sX u → DcZeroDesc u.regs acc →
    DcTranslateOutcome W sX u (AArch64_TranslateAddress va acc true size u)

/-- A byte of a zeroed block that may be stored keeping the invariant: off the model's UART page, and in the page of
an ok non-fetch write translation from the instruction start `sX` (so outside every walk's descriptors,
`DataMemoryBacked.tablesProtected`). -/
@[expose] def ZvaByteOK (sX : State) (a : BitVec 56) : Prop :=
  (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb a 55 16) ==
      Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false ∧
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access), Translate.cfgAt sX va = some c ∧
    acc.fetch = false ∧ acc.write = true ∧ ∃ alt ∈ (Translate.translate c (Translate.memOf sX) acc va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a.toNat / 4096 = pa / 4096

/-- **The DC ZVA store frame** (decision 264): from every strong call state `u`, a non-faulting translation of the
`DCZID_EL0`-aligned block (`Align_bits regval (zvaSize u.regs)`, `zvaSize u.regs` bytes) with the DC ZVA descriptor
built from `u`'s registers puts every byte of the block off the UART page and in the page of an ok non-fetch write
translation from `sX`. Named premise until plan item 2.6a. -/
@[expose] def ZvaStoreFrame (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (regval : BitVec 64) (u : State) (md : AddressDescriptor) (u' : State),
    ExecInvW W sX u → DcZeroDesc u.regs acc →
    AArch64_TranslateAddress (Align_bits regval (zvaSize u.regs)) acc true (zvaSize u.regs : Int) u = .ok md u' →
    IsFault md = false → ∀ i < zvaSize u.regs, ZvaByteOK sX (md.paddress.address + BitVec.ofNat 56 i)

end

variable {W : Footprint} {sX : State}

private theorem bind_errS {α β : Type} {x : SailM α} {k : α → SailM β} {s s' : State} {e : Sail.Error exception}
    (hx : x s = .error e s') : (x >>= k) s = .error e s' := by
  show EStateM.bind x k s = _
  simp only [EStateM.bind, hx]

/-- A `forIn` over an `IntRange` whose every step returns, with an invariant `P` on index, loop value and state,
followed by `k`. -/
private theorem runOK2_forIn {β γ : Type} {Is Iw E : State → Prop} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (k : β → SailM γ) (P : Int → β → State → Prop) (s : State)
    (h0 : P range.start init s)
    (hstep : ∀ i b s, i ∈ range → P i b s → ∃ b' t, body i b s = .ok (.yield b') t ∧ P (i + range.step) b' t)
    (hk : ∀ i b s, P i b s → RunOK2 Is Iw E (k b s)) :
    RunOK2 Is Iw E ((forIn range init body >>= k) s) := by
  suffices H : ∀ (b : β) (idx : Int) (al : _) (s : State), P idx b s →
      ∃ b' t i', IntRange.forIn'.loop range (fun i _ b => body i b) b idx al s = .ok b' t ∧ P i' b' t by
    obtain ⟨b', t, i', hrun, hP⟩ := H init range.start (by simp) s h0
    have hrun' : (forIn range init body : SailM β) s = .ok b' t := hrun
    rw [bind_okS hrun']
    exact hk i' b' t hP
  intro b idx al
  induction b, idx, al using IntRange.forIn'.loop.induct range with
  | case1 b idx al mem ih =>
    intro s hs
    obtain ⟨b', t, hb, hP⟩ := hstep idx b s mem hs
    obtain ⟨b'', t', i', hr, hP'⟩ := ih b' t hP
    refine ⟨b'', t', i', ?_, hP'⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left mem]
    rw [bind_okS hb]
    exact hr
  | case2 b idx al out =>
    intro s hs
    refine ⟨b, s, idx, ?_, hs⟩
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right out]
    rfl

end IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem zvaSize_eq (r : Regs) :
    zvaSize r = 4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat := by
  have e : ((4 : Int) * (2 : Int) ^ (((_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat : Nat) : Int)) =
      ((4 * 2 ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat : Nat) : Int) := by
    show (4 : Int) * (2 : Int) ^ (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)).toNat = _
    simp [Int.natCast_mul, Int.natCast_pow]
  unfold zvaSize
  dsimp only
  rw [e, Int.toNatChecked_of_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast]

private theorem runOK2_bind_ok {α β : Type} {Is Iw E : State → Prop} {x : SailM α} {k : α → SailM β}
    {s s' : State} {a : α} (hx : x s = .ok a s') (h : RunOK2 Is Iw E (k a s')) : RunOK2 Is Iw E ((x >>= k) s) := by
  rw [bind_okS hx]; exact h

private theorem runOK2_bind_err {α β : Type} {Is Iw E : State → Prop} {x : SailM α} {k : α → SailM β}
    {s s' : State} {e : Sail.Error exception} (hx : x s = .error e s')
    (h : RunOK2 Is Iw E (.error e s' : EStateM.Result (Sail.Error exception) State β)) :
    RunOK2 Is Iw E ((x >>= k) s) := by
  rw [bind_errS hx]; exact h

/-- A step keeping the registers and tags, whose memory keeps `TakenInv`, keeps `ExecInvW`. -/
private theorem execInvW_of_takenInv {s t : State} (hs : ExecInvW W sX s) (hr : t.regs = s.regs)
    (ht : t.tags = s.tags) (hT : TakenInv sX t) : ExecInvW W sX t := by
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hs
  obtain ⟨hE, hA⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := execW_iff.1 hE
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2,
    hr ▸ h3, hr ▸ h4, fun va' => (Translate.Proof.cfgAt_regs_only s t va' hr).trans (h5 va'), hT⟩, hr ▸ hA⟩,
    hr ▸ hres⟩

/-- One byte of the zeroed block: the byte-sized `DCZero` store returns `Fault_None` and keeps `ExecInvW`. -/
private theorem zvaByte_store (hB : DataMemoryBacked sX) {s : State} (hs : ExecInvW W sX s) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (hok : ZvaByteOK sX ad.paddress.address) :
    ∃ st t, PhysMemWrite ad 1 acc none (Zeros (n := 8)) s = .ok st t ∧ IsFault__2 st = false ∧
      ExecInvW W sX t := by
  obtain ⟨hU, va, c, a, hcfg, hf, hw, alt, halt, pa, attrs, nG, gp, hO, hpg⟩ := hok
  obtain ⟨st, t, hrun, hF, hmem, hr, -, -, -, htg, -⟩ :=
    Mem.Store.physMemWrite_run ad 1 acc (Zeros (n := 8)) s (by simp) hU
  refine ⟨st, t, hrun, hF, execInvW_of_takenInv hs hr htg ?_⟩
  have hTs : TakenInv sX s := (execW_iff.1 (execInv_iff.1 (execInvW_iff.1 hs).1).1).2.2.2.2.2
  refine takenInv_page hB hTs hcfg hf hw halt hO htg (fun x hx => ?_) (fun x hx => ?_)
  · by_cases hx0 : x = ad.paddress.address.toNat
    · rw [hx0]; exact hpg
    · exfalso
      apply hx
      rw [hmem, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?]
      exact Mem.Store.storeBytes_getElem?_out s.mem _ _ x (fun i hi he => hx0 (by omega))
  · rw [hmem]
    exact storeBytes_isSome s.mem _ _ x hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `AArch64_DataMemZero` of the DCZID block at a strong state whose registers built the DC ZVA descriptor. -/
theorem dataMemZero_runOK2 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX)
    (regval : BitVec 64) (acc : AccessDescriptor) (t1 : State) (hu1 : ExecInvW W sX t1)
    (hdesc : DcZeroDesc t1.regs acc) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_DataMemZero regval (Align_bits regval ↑(zvaSize t1.regs)) acc (↑(zvaSize t1.regs)) t1) := by
  have hMteS : ∀ s, ExecInvW W sX s → HaveMTE2Ext () s = .ok false s := fun s hs => by
    rw [HaveMTE2Ext, feature_run, (execInvW_featureAt_eq hs _).trans hM.noMTE2]
  have hTmeS : ∀ s, ExecInvW W sX s → HaveTME () s = .ok false s := fun s hs => by
    rw [HaveTME, feature_run, (execInvW_featureAt_eq hs _).trans
      ((execInvW_featureAt_eq hu1 _).symm.trans hu1.1.1.2.1.1.2.1)]
  let t2 := bumpState 1677 t1
  have hr2 : t2.regs = t1.regs := rfl
  have hu2 : ExecInvW W sX t2 := execInvW_same (s := t1) (t := t2) rfl rfl rfl hu1
  have hdesc2 : DcZeroDesc t2.regs acc := hdesc
  unfold AArch64_DataMemZero
  refine runOK2_bind_ok (s' := t2) rfl ?_
  refine runOK2_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine runOK2_bind_ok (a := false) (s' := t2) (by rw [bind_okS (hMteS t2 hu2)]; rfl) ?_
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have hO := hT acc (Align_bits regval ↑(zvaSize t1.regs)) ↑(zvaSize t1.regs) t2 hu2 hdesc2
  rcases hTr : AArch64_TranslateAddress (Align_bits regval ↑(zvaSize t1.regs)) acc true ↑(zvaSize t1.regs) t2 with
    ⟨md, t3⟩ | ⟨e, t3⟩
  · obtain ⟨hok, hfault⟩ := hO.1 md t3 hTr
    refine runOK2_bind_ok hTr ?_
    cases hF : IsFault md
    · have hu3 := hok hF
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      refine runOK2_bind_ok (hTmeS t3 hu3) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hbytes := hS acc regval t2 md t3 hu2 hdesc2 hTr hF
      rw [bind_assoc]
      refine runOK2_forIn _ _ _ _
        (fun i b s => ExecInvW W sX s ∧ 0 ≤ i ∧ b.1.paddress.address = md.paddress.address + BitVec.ofNat 56 i.toNat)
        t3 ⟨hu3, by simp, by simp⟩ ?_ ?_
      · intro i b s hi hP
        obtain ⟨md', ms'⟩ := b
        obtain ⟨hs, hi0, haddr⟩ := hP
        simp only at haddr
        have hilt : i.toNat < zvaSize t1.regs := by
          simp [Membership.mem] at hi
          omega
        have hbyte : ZvaByteOK sX md'.paddress.address := by rw [haddr]; exact hbytes _ hilt
        obtain ⟨st, t, hw, hF2, ht⟩ := zvaByte_store hB hs md' acc hbyte
        refine ⟨({ md' with paddress := { md'.paddress with address := BitVec.addInt md'.paddress.address 1 } }, st),
          t, ?_, ht, by dsimp only; omega, ?_⟩
        · dsimp only
          refine (bind_okS (a := false) (s' := s) ?_).trans ?_
          · rw [bind_okS (hMteS s hs)]; rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (bind_okS hw).trans ?_
          simp only [hF2, Bool.false_eq_true, ↓reduceIte]
          rfl
        · show BitVec.addInt md'.paddress.address 1 = md.paddress.address + BitVec.ofNat 56 (i + 1).toNat
          rw [haddr, show (i + 1).toNat = i.toNat + 1 by omega, BitVec.ofNat_add]
          show md.paddress.address + BitVec.ofNat 56 i.toNat + BitVec.ofInt 56 1 = _
          rw [BitVec.add_assoc]
          first | rfl | decide | simp
      · intro i b s hP
        simp only [pure_bind]
        exact hP.1
    · obtain ⟨shape, data, hregs, htags, hInv⟩ := hfault hF
      have hab : ∀ r, ∃ final, AArch64_Abort r md.fault t3 = .error (.User (.Error_ExceptionTaken ())) final ∧
          ReadAbortDone W sX final := fun r =>
        dataAbort_entry_inv hFp ha64 hu2 r md.fault.access data md.fault t3 shape rfl hregs htags hInv
      have hD : IsDebugException md.fault t3 = .ok (md.fault.statuscode == Fault.Fault_Debug) t3 := by
        have hne : (md.fault.statuscode != Fault.Fault_None) = true := hF
        unfold IsDebugException
        simp only [ArmFull.assert, PreSail.assert, hne, ↓reduceIte, pure_bind]
        rfl
      cases hdb : (md.fault.statuscode == Fault.Fault_Debug)
      · obtain ⟨final, hab', hdone⟩ := hab regval
        refine runOK2_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ?_
        · rw [bind_okS hD]; simp only [hdb, Bool.false_eq_true, ↓reduceIte]; exact hab'
        · exact (runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using ⟨.dataAbort, hdone.1, hdone.2⟩⟩
      · obtain ⟨final, hab', hdone⟩ := hab (Align_bits regval ↑(zvaSize t1.regs))
        refine runOK2_bind_err (e := .User (.Error_ExceptionTaken ())) (s' := final) ?_ ?_
        · rw [bind_okS hD]; simp only [hdb, ↓reduceIte]; exact hab'
        · exact (runOK2_user (.Error_ExceptionTaken ()) final).2
            ⟨by simp [AllowedExc, IsExceptionTaken], by simpa [IsExceptionTaken] using ⟨.dataAbort, hdone.1, hdone.2⟩⟩
  · exact runOK2_bind_err hTr (hO.2 e t3 hTr)

end

end IsaWitness.Std.Cycle.Proof.DcVa

namespace IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `AArch64_MemZero _ Data` from a strong EL0 state: the block size assert holds (`ZeroBlockWellFormed`), FEAT_MTE2
is absent, the DC ZVA descriptor is built (`createAccDescDCZero_same`), then `dataMemZero_runOK2`. -/
theorem memZero_runOK2 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX) (regval : BitVec 64) (u : State)
    (hu : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_MemZero regval .CacheType_Data u) := by
  have uc := SysOpsW.userCtx_of_strong hu.1.1
  have hTme : featureAt u.regs .FEAT_TME = false := hu.1.1.2.1.1.2.1
  have hMte : featureAt u.regs .FEAT_MTE2 = false := (execInvW_featureAt_eq hu _).trans hM.noMTE2
  obtain ⟨acc, t1, hacc, hr1, hm1, ht1⟩ := Mem.createAccDescDCZero_same false true u uc.el0 uc.noAArch32Above
    uc.aa64el0 uc.securityEncoding uc.aarch64 hTme
  have hu1 : ExecInvW W sX t1 := execInvW_same hr1 hm1 ht1 hu
  have hzb := hZB u hu
  have hsz : zvaSize u.regs =
      Int.toNatChecked (4 * 2 ^ ((_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get u.regs)).toNat : Int)) := rfl
  have hA : (zvaSize u.regs ≤b MAX_ZERO_BLOCK_SIZE) = true := by
    have h1 := hzb.1
    rw [zvaSize_eq]
    simp only [decide_eq_true_eq, ge_iff_le]
    first | exact decide_eq_true h1 | exact Nat.ble_eq.2 h1 | simpa using h1
  unfold AArch64_MemZero
  rw [bind_okS (x := (readReg Register.DCZID_EL0 : SailM (BitVec 64))) (s' := u)
    (a := Register.DCZID_EL0.get u.regs) rfl]
  dsimp only
  rw [← hsz]
  simp only [hA, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  rw [bind_okS (show HaveMTE2Ext () u = .ok false u by rw [HaveMTE2Ext, feature_run, hMte])]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show (CacheType.CacheType_Data == CacheType.CacheType_Tag ||
      CacheType.CacheType_Data == CacheType.CacheType_Data_Tag) = false from rfl,
    show (CacheType.CacheType_Data == CacheType.CacheType_Data) = true from rfl]
  rw [bind_okS hacc]
  simp only [Bool.true_or, ↓reduceIte]
  have e : zvaSize t1.regs = zvaSize u.regs := by rw [hr1]
  rw [← e]
  exact dataMemZero_runOK2 hFp ha64 hB hM hT hS regval acc t1 hu1 ⟨u, t1, hr1.symm, hacc⟩

/-- `DCZID_EL0` is not in any gap footprint, so a strong state keeps the instruction start's block size. -/
theorem zeroBlock_of_gapCtx (hC : GapCtx W sX) {u : State} (hu : ExecInvW W sX u) :
    ZeroBlockWellFormed u.regs := by
  have hd : ∀ l' ∈ W, LocAlg.overlap (.bBitVec_64 .DCZID_EL0) l' = false :=
    noOverlap_of_gapCtx hC (L := [.bBitVec_64 .DCZID_EL0]) (by unfold gapFpBound; decide +kernel) _ (by simp)
  have h : Footprint.restore W sX.regs u.regs = sX.regs := hu.2
  have e : LocAlg.AgreeAt (.bBitVec_64 .DCZID_EL0) u.regs sX.regs := by
    unfold LocAlg.AgreeAt
    calc (Loc.bBitVec_64 .DCZID_EL0).copy u.regs sX.regs
        = (Loc.bBitVec_64 .DCZID_EL0).copy u.regs (Footprint.restore W sX.regs u.regs) := by rw [h]
      _ = Footprint.restore W sX.regs ((Loc.bBitVec_64 .DCZID_EL0).copy u.regs u.regs) :=
          LocAlg.copy_restore_comm hd _ _ _
      _ = sX.regs := by rw [LocAlg.copy_self, h]
  unfold LocAlg.AgreeAt at e
  have hz : Register.DCZID_EL0.get u.regs = Register.DCZID_EL0.get sX.regs := by
    have := congrArg (fun q : Regs => q.bank_BitVec_64 .DCZID_EL0) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  have h0 := (censusReady_of_gapCtx hC).zeroBlock
  unfold ZeroBlockWellFormed at h0 ⊢
  rw [hz, execInvW_featureAt_eq hu]
  exact h0

end

end IsaWitness.Std.Cycle.Proof.DcVa
