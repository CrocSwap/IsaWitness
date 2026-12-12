/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKits
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKits
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControlRel2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleStxrMonitorReceipt
public import IsaWitness.Std.Kit.LoadStore.Single
public import IsaWitness.Std.Kit.LoadStore.Writeback
public import IsaWitness.Std.Kit.LoadStore.WbDecode
public import IsaWitness.Std.Kit.LoadStore.RegOffset
public import IsaWitness.Std.Arch.LoadStore.Pair
public import IsaWitness.Std.Kit.LoadStore.PairOverlap
public import IsaWitness.Std.Arch.LoadStore.PairDecode
public import IsaWitness.Std.Kit.Memory.Internal.Atomic
public import IsaWitness.Std.Kit.Memory.Internal.MemFeatureGate
public import IsaWitness.Std.Kit.LoadStore.Ordered
public import IsaWitness.Std.Kit.Memory.Internal.Exclusive
public import IsaWitness.Std.Kit.Memory.Internal.ExclStoreCU
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemControlRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemHeadVARel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMem

public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemGprKits`: Paired soundness for all 14 GPR memory `Prog` kits

Proves `ProgPairV2` for every GPR memory `Prog` builder covering all 64 GPR `.explicitDataMem`
forms (62 non-STXR GPR forms + 2 `STXR`/`STLXR` forms with `exclStoreObservedTrace`):
- `Single`: `loadUProg`, `storeUProg`
- `Writeback`: `loadProg`, `storeProg`, `wbOverlapLD`, `wbOverlapST`
- `RegOffset`: `regLoadProg`, `regStoreProg`, `regDecode`
- `Pair`: `pairLoadProg`, `pairStoreProg`, `pairOverlap`, `ldpOverlap`, `pairOverlapLD`
- `Atomic`: `casSingleProg`, `atomicLdProg`, `swpSingleProg`, `featGuardProg`, `lseBumpEodProg`
- `Ordered`: `orderedLoadProg`, `orderedStoreProg`
- `Exclusive`: `exclLoadSingleProg`, `exclStoreCUProg`
-/

namespace IsaWitness.Std.Leak.Rel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.MemFeatureGate IsaWitness.Std.LdstKit.ExclStoreCU
open IsaWitness.Std.Forms.AddSubShift

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-! ## 1. `Undef` determinism and public-register lemmas -/

theorem undef_det_range (lo hi : Int) :
    ∀ D l (a b : State) v1 v2, LowEq D a b →
      (Undef.range lo hi).run l a = .ok v1 a →
      (Undef.range lo hi).run l b = .ok v2 b → v1 = v2 := by
  intro D l a b v1 v2 hlow h1 h2
  have hcs : a.choiceState = b.choiceState := by
    have hr := hlow.rest; cases a; cases b; cases hr; rfl
  simp only [Undef.run, ArmFull.undefined_range_at, PreSail.undefined_range_at] at h1 h2
  by_cases hle : lo ≤ hi
  · simp only [hle, ↓reduceIte, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure] at h1 h2
    cases h1; cases h2; rw [hcs]
  · simp only [hle, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at h1
    cases h1

theorem undef_det_bits (n : Nat) :
    ∀ D l (a b : State) v1 v2, LowEq D a b →
      (Undef.bits n).run l a = .ok v1 a →
      (Undef.bits n).run l b = .ok v2 b → v1 = v2 := by
  intro D l a b v1 v2 hlow h1 h2
  have hcs : a.choiceState = b.choiceState := by
    have hr := hlow.rest; cases a; cases b; cases hr; rfl
  simp only [Undef.run, ArmFull.undefined_bitvector_at, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, Bind.bind, EStateM.bind,
    Pure.pure, EStateM.pure] at h1 h2
  cases h1; cases h2; rw [hcs]

theorem undef_det_accessDescriptor :
    ∀ D l (a b : State) v1 v2, LowEq D a b →
      (Undef.model .AccessDescriptor).run l a = .ok v1 a →
      (Undef.model .AccessDescriptor).run l b = .ok v2 b → v1 = v2 :=
  fun D l a b v1 v2 hlow h1 h2 =>
    ((LQPLeaf.ArmFull.Functions.undefined_AccessDescriptor l ()).ok D a b a b v1 v2 hlow h1 h2).1

private theorem uc_sysEq_sp {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    SysEq r1 { r2 with SP_EL0 := r1.SP_EL0 } where
  feat := by
    have eq := congrArg (fun q : Regs => q.FeatureImpl) h
    simpa [userContentOf] using eq.symm
  sp := rfl
  tstate := by
    have eq := congrArg (fun q : Regs => q.TSTATE) h
    simpa [userContentOf] using eq.symm
  inflight := by
    have eq := congrArg (fun q : Regs => q.bank_Bool .SPESampleInFlight) h
    simpa [userContentOf] using eq.symm
  subclass := by
    have eq := congrArg (fun q : Regs => q.bank_BitVec_8 .SPESampleSubclass) h
    simpa [userContentOf] using eq.symm
  b64 := fun k hk => by
    have eq := congrArg (fun q : Regs => q.bank_BitVec_64 k) h
    have hne1 : k ≠ .TPIDR_EL0 := by
      intro heq; subst heq; simp [sys64] at hk
    have hne2 : k ≠ .TPIDR2_EL0 := by
      intro heq; subst heq; simp [sys64] at hk
    have hne3 : k ≠ .SPSR_EL1 := by
      intro heq; subst heq; simp [sys64] at hk
    have hne4 : k ≠ .SPSR_EL2 := by
      intro heq; subst heq; simp [sys64] at hk
    simpa [userContentOf, Register.TPIDR_EL0, Register.TPIDR2_EL0, Register.SPSR_EL1, Register.SPSR_EL2,
      Regs.ref_BitVec_64, hne1, hne2, hne3, hne4] using eq.symm

theorem uc_featureAt_eq (feat : Feature) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    featureAt r1 feat = featureAt r2 feat := by
  have hfi := (uc_sysEq_sp h).feat
  simp only [featureAt, hfi]

theorem uc_pstate_el_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    r1.PSTATE.EL = r2.PSTATE.EL := by
  have eq := congrArg (fun q : Regs => q.PSTATE.EL) h
  simpa [userContentOf] using eq.symm

theorem uc_speInFlight_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    Register.SPESampleInFlight.get r1 = Register.SPESampleInFlight.get r2 := by
  have eq := congrArg Register.SPESampleInFlight.get h
  simpa [userContentOf, Register.SPESampleInFlight, Regs.ref_Bool] using eq.symm

theorem uc_accSites_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accSites r1 = accSites r2 :=
  (accSites_agree (uc_sysEq_sp h)).trans rfl

theorem uc_accGPR0_eq (memop : MemOp) (nt tc : Bool) (D : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accGPR0 memop nt false tc D r1 = accGPR0 memop nt false tc D r2 :=
  (accGPR0_agree (uc_sysEq_sp h) memop nt tc D).trans rfl

theorem uc_regime0Sites_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    regime0Sites r1 = regime0Sites r2 :=
  (regime0Sites_agree (uc_sysEq_sp h)).trans rfl

theorem uc_sctlr0_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    sctlr0 r1 = sctlr0 r2 :=
  (sctlr0_agree (uc_sysEq_sp h)).trans rfl

theorem uc_bigEnd_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    bigEnd r1 = bigEnd r2 := by
  simp only [bigEnd, uc_sctlr0_eq h]

theorem uc_bigEnd0_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    LdstKit.BigEnd.bigEnd0 r1 = LdstKit.BigEnd.bigEnd0 r2 := by
  simp only [LdstKit.BigEnd.bigEnd0, uc_sctlr0_eq h]

theorem uc_tmeFlag_eq {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    tmeFlag r1 = tmeFlag r2 :=
  (tmeFlag_agree (uc_sysEq_sp h)).trans rfl

theorem uc_newAccDescGPR0_eq (D : AccessDescriptor) {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    newAccDescGPR0 D r1 = newAccDescGPR0 D r2 := by
  have he := uc_sysEq_sp h
  have hs : security0 r1 = security0 r2 := (security0_agree he).trans rfl
  have hm : mpamGPR0 r1 = mpamGPR0 r2 := (mpamGPR0_agree he).trans rfl
  simp only [newAccDescGPR0, uc_pstate_el_eq h, hs, hm]

theorem uc_accAcqRel0_eq (memop : MemOp) (tc : Bool) (D : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accAcqRel0 memop tc D r1 = accAcqRel0 memop tc D r2 := by
  simp only [accAcqRel0, uc_newAccDescGPR0_eq D h, uc_tmeFlag_eq h]

theorem uc_accLOR0_eq (memop : MemOp) (tc : Bool) (D : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accLOR0 memop tc D r1 = accLOR0 memop tc D r2 := by
  simp only [accLOR0, uc_newAccDescGPR0_eq D h, uc_tmeFlag_eq h]

theorem uc_accAtomicOp0_eq (op : MemAtomicOp) (acq rel tc : Bool) (D : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accAtomicOp0 op acq rel tc D r1 = accAtomicOp0 op acq rel tc D r2 := by
  simp only [accAtomicOp0, uc_newAccDescGPR0_eq D h, uc_tmeFlag_eq h]

theorem uc_accExLDST0_eq (memop : MemOp) (acqrel tc : Bool) (D : AccessDescriptor)
    {r1 r2 : Regs} (h : UserContentRegsEq r1 r2) :
    accExLDST0 memop acqrel tc D r1 = accExLDST0 memop acqrel tc D r2 := by
  simp only [accExLDST0, uc_newAccDescGPR0_eq D h, uc_tmeFlag_eq h]

/-! ## 2. Building blocks (`eodW`, `spe*`, `setX`, `setBase`, `wbTail`, `spCheckProg`, `baseProg`, `bigEndProg`, `acc*Prog`) -/

theorem pr_nopProg : ProgReach nopProg := by unfold nopProg; exact pr_raise
theorem pp_nopProg : ProgPairV2 nopProg nopProg := by unfold nopProg; exact pp_raise
theorem pr_undefProg : ProgReach undefProg := by unfold undefProg; exact pr_raise
theorem pp_undefProg : ProgPairV2 undefProg undefProg := by unfold undefProg; exact pp_raise

theorem pr_eodW (b : Bool) {k : Prog} (hk : ProgReach k) : ProgReach (EodCases.eodW b k) := by
  cases b with
  | false => exact hk
  | true =>
    unfold EodCases.eodW EodCases.bteCall
    refine pr_test _ (fun s t _ h => ?_) hk
    rw [Prog.run_call] at h; split at h
    · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact (branchTargetException_noOk _ s v w oc).elim
    · cases h

theorem pp_eodW (b : Bool) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (EodCases.eodW b k1) (EodCases.eodW b k2) := by
  cases b with
  | false => exact hk
  | true =>
    unfold EodCases.eodW EodCases.bteCall
    refine pp_test_noOk_t _ _ (fun s u h => ?_) (fun s u h => ?_) hk
    · rw [Prog.run_call] at h; split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h
    · rw [Prog.run_call] at h; split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h

theorem pr_speTail : ProgReach speTail := by
  unfold speTail
  exact pr_test_false_of_entry _ (fun s h => h.release.ctrl.speNotInFlight) pr_done

theorem pp_speTail : ProgPairV2 speTail speTail := by
  unfold speTail
  exact pp_test_false_of_entry (fun s h => h.release.ctrl.speNotInFlight)
    (fun _ _ h => uc_speInFlight_eq h) pp_done

theorem pr_speExtendedTail (ar excl at' : BitVec 1) (isLoad : Bool) :
    ProgReach (speExtendedTail ar excl at' isLoad) := by
  unfold speExtendedTail
  exact pr_test_false_of_entry _ (fun s h => h.release.ctrl.speNotInFlight) pr_done

theorem pp_speExtendedTail (ar excl at' : BitVec 1) (isLoad : Bool) :
    ProgPairV2 (speExtendedTail ar excl at' isLoad) (speExtendedTail ar excl at' isLoad) := by
  unfold speExtendedTail
  exact pp_test_false_of_entry (fun s h => h.release.ctrl.speNotInFlight)
    (fun _ _ h => uc_speInFlight_eq h) pp_done

theorem speExtendedTail_events (ar excl at' : BitVec 1) (isLoad : Bool) (u t : State)
    (h : (speExtendedTail ar excl at' isLoad).run u = .ok () t) : t.events = u.events := by
  unfold speExtendedTail at h
  rw [Prog.run_test] at h
  split at h
  · rw [Prog.run_call] at h
    cases oc : (Call.profile (.speSampleExtendedLoadStore ar excl at' isLoad)).run u with
    | error _ _ => rw [oc] at h; cases h
    | ok v w =>
      rw [oc] at h; dsimp only at h; rw [Prog.run_done] at h; cases h
      exact (speSampleExtendedLoadStore_pair ar excl at' isLoad (fun _ => False) u u t t
        ⟨UserContentRegsEq.refl _, fun _ _ => rfl, rfl⟩ oc oc).1
  · rw [Prog.run_done] at h; cases h; rfl

theorem speExtendedTail_pure (ar excl at' : BitVec 1) (isLoad : Bool)
    (D' : Nat → Prop) (u1 u2 t1 t2 : State) (hlow : LowEq D' u1 u2)
    (h1 : (speExtendedTail ar excl at' isLoad).run u1 = .ok () t1)
    (h2 : (speExtendedTail ar excl at' isLoad).run u2 = .ok () t2) :
    t1.events = u1.events ∧ t2.events = u2.events ∧ LowEq D' t1 t2 := by
  unfold speExtendedTail at h1 h2
  rw [Prog.run_test] at h1 h2
  have hfl := uc_speInFlight_eq hlow.regs
  rw [← hfl] at h2
  split at h1
  · rename_i hc; simp only [hc, ↓reduceIte] at h2
    rw [Prog.run_call] at h1 h2
    cases oc1 : (Call.profile (.speSampleExtendedLoadStore ar excl at' isLoad)).run u1 with
    | error _ _ => rw [oc1] at h1; cases h1
    | ok v1 w1 =>
      cases oc2 : (Call.profile (.speSampleExtendedLoadStore ar excl at' isLoad)).run u2 with
      | error _ _ => rw [oc2] at h2; cases h2
      | ok v2 w2 =>
        rw [oc1] at h1; rw [oc2] at h2; dsimp only at h1 h2
        rw [Prog.run_done] at h1 h2; cases h1; cases h2
        exact speSampleExtendedLoadStore_pair ar excl at' isLoad D' u1 u2 t1 t2 hlow oc1 oc2
  · rename_i hc; simp only [hc] at h2
    rw [Prog.run_done] at h1 h2; cases h1; cases h2
    exact ⟨rfl, rfl, hlow⟩

theorem pr_speSetDataVATail (addr : BitVec 64) {k : Prog} (hk : ProgReach k) :
    ProgReach (speSetDataVATail addr k) := by
  unfold speSetDataVATail
  exact pr_test_false_of_entry _ (fun s h => h.release.ctrl.speNotInFlight) hk

theorem pp_speSetDataVATail (addr1 addr2 : BitVec 64) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (speSetDataVATail addr1 k1) (speSetDataVATail addr2 k2) := by
  unfold speSetDataVATail
  exact pp_test_false_of_entry (fun s h => h.release.ctrl.speNotInFlight)
    (fun _ _ h => uc_speInFlight_eq h) hk

private theorem xFp_user (d : BitVec 5) : ∀ l ∈ xFp d, isUserContentFootprintLoc l = true := by
  intro l hl
  unfold xFp at hl
  split at hl
  · simp only [List.mem_singleton] at hl; subst hl; rfl
  · cases hl

private theorem spFp_user : ∀ l ∈ spFp, isUserContentFootprintLoc l = true := by
  intro l hl; simp only [spFp, List.mem_singleton] at hl; subst hl; rfl

theorem setX_speExtendedTail_events (d : BitVec 5) (v : BitVec 64) (ar excl at' : BitVec 1)
    (isLoad : Bool) (u t : State)
    (h : (setX d v (speExtendedTail ar excl at' isLoad)).run u = .ok () t) : t.events = u.events := by
  unfold setX at h; rw [Prog.run_setRegs] at h
  exact speExtendedTail_events ar excl at' isLoad { u with regs := writeX64 d v u.regs } t h

theorem setX_speExtendedTail_pure (d : BitVec 5) (v1 v2 : BitVec 64) (ar excl at' : BitVec 1)
    (isLoad : Bool) (D' : Nat → Prop) (u1 u2 t1 t2 : State) (hlow : LowEq D' u1 u2)
    (h1 : (setX d v1 (speExtendedTail ar excl at' isLoad)).run u1 = .ok () t1)
    (h2 : (setX d v2 (speExtendedTail ar excl at' isLoad)).run u2 = .ok () t2) :
    t1.events = u1.events ∧ t2.events = u2.events ∧ LowEq D' t1 t2 := by
  unfold setX at h1 h2; rw [Prog.run_setRegs] at h1 h2
  have hlow' := lowEq_setRegs_user (x_frames d v1) (x_frames d v2)
    (xFp_user d) (xFp_user d) hlow
  exact speExtendedTail_pure ar excl at' isLoad D' { u1 with regs := writeX64 d v1 u1.regs } { u2 with regs := writeX64 d v2 u2.regs } t1 t2 hlow' h1 h2

theorem pr_setX (d : BitVec 5) (v : BitVec 64) {k : Prog} (hk : ProgReach k) :
    ProgReach (setX d v k) :=
  pr_setRegs_user (xFp_user d) hk

theorem pp_setX (d : BitVec 5) (v1 v2 : BitVec 64) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (setX d v1 k1) (setX d v2 k2) :=
  pp_setRegs_user (xFp_user d) (xFp_user d) hk

theorem pr_setSP (v : BitVec 64) {k : Prog} (hk : ProgReach k) :
    ProgReach (setSP v k) :=
  pr_setRegs_user spFp_user hk

theorem pp_setSP (v1 v2 : BitVec 64) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (setSP v1 k1) (setSP v2 k2) :=
  pp_setRegs_user spFp_user spFp_user hk

theorem pr_setBase (Rn : BitVec 5) (v : BitVec 64) {k : Prog} (hk : ProgReach k) :
    ProgReach (setBase Rn v k) := by
  unfold setBase; split
  · exact pr_setSP v hk
  · exact pr_setX Rn v hk

theorem pp_setBase (Rn : BitVec 5) (v1 v2 : BitVec 64) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (setBase Rn v1 k1) (setBase Rn v2 k2) := by
  unfold setBase; split
  · exact pp_setSP v1 v2 hk
  · exact pp_setX Rn v1 v2 hk

theorem pr_wbTail (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) :
    ProgReach (wbTail Rn wb wbU a) := by
  unfold wbTail
  split
  · split
    · exact pr_choose 6 (.bits 64) trivial fun _ => pr_setBase Rn _ pr_speTail
    · exact pr_setBase Rn _ pr_speTail
  · exact pr_speTail

theorem pp_wbTail (Rn : BitVec 5) (wb wbU : Bool) (a1 a2 : BitVec 64) :
    ProgPairV2 (wbTail Rn wb wbU a1) (wbTail Rn wb wbU a2) := by
  unfold wbTail
  split
  · split
    · exact pp_choose 6 (.bits 64) trivial (undef_det_bits 64) fun _ => pp_setBase Rn _ _ pp_speTail
    · exact pp_setBase Rn a1 a2 pp_speTail
  · exact pp_speTail

theorem pr_spCheckProg {k : Prog} (hk : ProgReach k) : ProgReach (spCheckProg k) := by
  unfold spCheckProg
  refine pr_bump 1352 (pr_skip _ (pr_test _ (fun s t _ h => ?_) hk))
  rw [Prog.run_call] at h; split at h
  · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact (spAlignmentFault_noOk s v w oc).elim
  · cases h

theorem pp_spCheckProg {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (spCheckProg k1) (spCheckProg k2) := by
  unfold spCheckProg
  refine pp_bump 1352 (pp_skip (fun r1 r2 h => by simp only [uc_regime0Sites_eq h]) ?_)
  refine pp_test_noOk_t _ _ (fun s u h => ?_) (fun s u h => ?_) hk
  · rw [Prog.run_call] at h; split at h
    · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact spAlignmentFault_noOk s v w oc
    · cases h
  · rw [Prog.run_call] at h; split at h
    · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact spAlignmentFault_noOk s v w oc
    · cases h

theorem pr_baseProg (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ a, ProgReach (k a)) :
    ProgReach (baseProg Rn k) := by
  unfold baseProg; split
  · exact pr_spCheckProg (pr_peek _ hk)
  · exact pr_peek _ hk

theorem pp_baseProg (Rn : BitVec 5) {k1 k2 : BitVec 64 → Prog}
    (hk : ∀ a1 a2, ProgPairV2 (k1 a1) (k2 a2)) :
    ProgPairV2 (baseProg Rn k1) (baseProg Rn k2) := by
  unfold baseProg; split
  · exact pp_spCheckProg (pp_peek_any _ _ hk)
  · exact pp_peek_any _ _ hk

theorem pr_bigEndProg {k : Bool → Prog} (hk : ∀ b, ProgReach (k b)) :
    ProgReach (bigEndProg k) := by
  unfold bigEndProg
  exact pr_bump 739 (pr_skip _ (pr_bump 667 (pr_peek _ hk)))

theorem pp_bigEndProg {k1 k2 : Bool → Prog} (hk : ∀ b, ProgPairV2 (k1 b) (k2 b)) :
    ProgPairV2 (bigEndProg k1) (bigEndProg k2) := by
  unfold bigEndProg
  exact pp_bump 739 (pp_skip (fun _ _ h => uc_regime0Sites_eq h)
    (pp_bump 667 (pp_peek_pub (fun _ _ h => uc_bigEnd_eq h) hk)))

theorem pr_accGPRProg (memop : MemOp) (nt tc : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ProgReach (k acc)) :
    ProgReach (accGPRProg memop nt false tc k) := by
  unfold accGPRProg
  refine pr_choose 769 (.model .AccessDescriptor) adDraw_pure fun D => pr_skip _ ?_
  exact fun s t hent h => by
    rw [Prog.run_peek] at h
    exact hk (accGPR0 memop nt false tc D s.regs) rfl (accGPR0_release memop nt tc D hent.release.ctrl) s t hent h

theorem pp_accGPRProg (memop : MemOp) (nt tc : Bool) {k1 k2 : AccessDescriptor → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ProgPairV2 (k1 acc) (k2 acc)) :
    ProgPairV2 (accGPRProg memop nt false tc k1) (accGPRProg memop nt false tc k2) := by
  unfold accGPRProg
  refine pp_choose 769 (.model .AccessDescriptor) adDraw_pure undef_det_accessDescriptor fun D =>
    pp_skip (fun _ _ h => uc_accSites_eq h) ?_
  exact fun D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    have heq := uc_accGPR0_eq memop nt tc D hlow.regs
    rw [← heq] at h2
    exact hk (accGPR0 memop nt false tc D s1.regs) rfl (accGPR0_release memop nt tc D hent1.release.ctrl) D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pp_accDescProg {f : AccessDescriptor → Regs → AccessDescriptor}
    (hf : ∀ D r1 r2, UserContentRegsEq r1 r2 → f D r1 = f D r2)
    (hel : ∀ D r, r.PSTATE.EL = EL0 → (f D r).el = EL0)
    (hrel : ∀ D r, IsaWitness.Std.Mem.security0 r = .SS_NonSecure → featureAt r .FEAT_TME = false →
      isReleaseAccType (f D r))
    {k1 k2 : AccessDescriptor → Prog}
    (hk : ∀ acc, acc.el = EL0 → isReleaseAccType acc → ProgPairV2 (k1 acc) (k2 acc)) :
    ProgPairV2 (accDescProg f k1) (accDescProg f k2) := by
  unfold accDescProg
  refine pp_choose 769 (.model .AccessDescriptor) adDraw_pure undef_det_accessDescriptor fun D =>
    pp_skip (fun _ _ h => uc_accSites_eq h) ?_
  exact fun D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_peek] at h1 h2
    have heq := hf D s1.regs s2.regs hlow.regs
    rw [← heq] at h2
    exact hk (f D s1.regs) (hel D s1.regs hent1.release.ctrl.atEL0) (hrel D s1.regs hent1.release.ctrl.secNS hent1.release.ctrl.tmeOff)
      D' s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem pr_storeDataProg (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) {k : BitVec dsz → Prog}
    (hk : ∀ d, ProgReach (k d)) : ProgReach (storeDataProg dsz Rt rtU k) := by
  unfold storeDataProg; split
  · exact pr_choose 6 (.bits dsz) trivial fun u => hk (Sail.BitVec.castWidth u)
  · exact pr_peek _ hk

theorem pp_storeDataProg (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) {k1 k2 : BitVec dsz → Prog}
    (hk : ∀ d1 d2, ProgPairV2 (k1 d1) (k2 d2)) :
    ProgPairV2 (storeDataProg dsz Rt rtU k1) (storeDataProg dsz Rt rtU k2) := by
  unfold storeDataProg; split
  · exact pp_choose 6 (.bits dsz) trivial (undef_det_bits dsz) fun u =>
      hk (Sail.BitVec.castWidth u) (Sail.BitVec.castWidth u)
  · exact pp_peek_any _ _ hk

theorem pr_setPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz)
    {k : Prog} (hk : ProgReach k) : ProgReach (setPair dsz signed rtU Rt Rt2 d1 d2 k) := by
  unfold setPair; split
  · exact pr_choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) trivial fun _ =>
      pr_choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) trivial fun _ =>
        pr_setX Rt _ (pr_setX Rt2 _ hk)
  · exact pr_setX Rt _ (pr_setX Rt2 _ hk)

theorem pp_setPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5)
    (d1a d2a d1b d2b : BitVec dsz) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (setPair dsz signed rtU Rt Rt2 d1a d2a k1)
      (setPair dsz signed rtU Rt Rt2 d1b d2b k2) := by
  unfold setPair; split
  · exact pp_choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) trivial
      (undef_det_bits (Sail.Int.toNatChecked (dsz : Int))) fun _ =>
      pp_choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) trivial
        (undef_det_bits (Sail.Int.toNatChecked (dsz : Int))) fun _ =>
        pp_setX Rt _ _ (pp_setX Rt2 _ _ hk)
  · exact pp_setX Rt _ _ (pp_setX Rt2 _ _ hk)

/-! ## 3. GPR `Prog` kit theorems (Single, Writeback, RegOffset, Pair, Atomic, Ordered, Exclusive) -/

theorem loadUProg_pair (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    ProgPairV2 (loadUProg dsz regsize signed Rn Rt offset)
      (loadUProg dsz regsize signed Rn Rt offset) := by
  unfold loadUProg
  refine pp_bump 4463 (pp_bump 4464 (pp_accGPRProg .MemOp_LOAD false _ fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_call_mem_read (base1 + offset) (base2 + offset) (dbytes dsz) acc hel hrel
        (fun d => pr_setX Rt _ pr_speTail) (fun d => pr_setX Rt _ pr_speTail)
        (fun _ d1 d2 => pp_setX Rt _ _ pp_speTail)))

theorem storeUProg_pair (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) :
    ProgPairV2 (storeUProg dsz Rn Rt offset) (storeUProg dsz Rn Rt offset) := by
  unfold storeUProg
  refine pp_bump 4463 (pp_bump 4464 (pp_accGPRProg .MemOp_STORE false _ fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_peek_any _ _ fun d1 d2 =>
        pp_call_mem_write (base1 + offset) (base2 + offset) (dbytes dsz) acc
          (Sail.BitVec.castWidth d1) (Sail.BitVec.castWidth d2) hel hrel
          (fun _ => pr_speTail) (fun _ => pr_speTail) (fun _ => pp_speTail)))

theorem loadProg_pair (l1 l2 dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
    (offset : BitVec 64) (post wb wbU tc : Bool) :
    ProgPairV2 (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc)
      (loadProg l1 l2 dsz regsize signed Rn Rt offset post wb wbU tc) := by
  unfold loadProg
  refine pp_bump l1 (pp_bump l2 (pp_accGPRProg .MemOp_LOAD false tc fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_call_mem_read (if post then base1 else base1 + offset) (if post then base2 else base2 + offset)
        (dbytes dsz) acc hel hrel
        (fun d => pr_setX Rt _ (pr_wbTail Rn wb wbU (base1 + offset)))
        (fun d => pr_setX Rt _ (pr_wbTail Rn wb wbU (base2 + offset)))
        (fun _ d1 d2 => pp_setX Rt _ _ (pp_wbTail Rn wb wbU (base1 + offset) (base2 + offset)))))

theorem storeProg_pair (l1 l2 dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    ProgPairV2 (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc)
      (storeProg l1 l2 dsz Rn Rt offset post wb wbU rtU tc) := by
  unfold storeProg
  refine pp_bump l1 (pp_bump l2 (pp_accGPRProg .MemOp_STORE false tc fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_storeDataProg dsz Rt rtU fun d1 d2 =>
        pp_call_mem_write (if post then base1 else base1 + offset) (if post then base2 else base2 + offset)
          (dbytes dsz) acc (Sail.BitVec.castWidth d1) (Sail.BitVec.castWidth d2) hel hrel
          (fun _ => pr_wbTail Rn wb wbU (base1 + offset))
          (fun _ => pr_wbTail Rn wb wbU (base2 + offset))
          (fun _ => pp_wbTail Rn wb wbU (base1 + offset) (base2 + offset))))

theorem wbOverlapLD_pair (b overlap : Bool) {k1 k2 : Bool → Bool → Prog}
    (hk : ∀ wb wbU, ProgPairV2 (k1 wb wbU) (k2 wb wbU)) :
    ProgPairV2 (wbOverlapLD b overlap k1) (wbOverlapLD b overlap k2) := by
  unfold wbOverlapLD; split
  · refine pp_choose 1208 (.range 0 3) (show (0 : Int) ≤ 3 by decide) (undef_det_range 0 3) fun v => ?_
    split
    · exact pp_eodW b pp_nopProg
    · exact pp_eodW b pp_undefProg
    · exact pp_eodW b (hk true true)
    · exact pp_eodW b (hk false false)
  · exact pp_eodW b (hk true false)

theorem wbOverlapST_pair (b overlap : Bool) {k1 k2 : Bool → Prog}
    (hk : ∀ rtU, ProgPairV2 (k1 rtU) (k2 rtU)) :
    ProgPairV2 (wbOverlapST b overlap k1) (wbOverlapST b overlap k2) := by
  unfold wbOverlapST; split
  · refine pp_choose 1209 (.range 0 3) (show (0 : Int) ≤ 3 by decide) (undef_det_range 0 3) fun v => ?_
    split
    · exact pp_eodW b (hk false)
    · exact pp_eodW b pp_nopProg
    · exact pp_eodW b pp_undefProg
    · exact pp_eodW b (hk true)
  · exact pp_eodW b (hk false)

theorem regLoadProg_pair (dsz regsize : Nat) (signed : Bool) (Rn Rt Rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    ProgPairV2 (regLoadProg dsz regsize signed Rn Rt Rm ext sh)
      (regLoadProg dsz regsize signed Rn Rt Rm ext sh) := by
  unfold regLoadProg
  refine pp_peek_any _ _ fun v1 v2 => pp_bumps Forms.AddSubExtend.extendSites ?_
  unfold loadProg
  refine pp_bump 4546 (pp_bump 4547 (pp_accGPRProg .MemOp_LOAD false true fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_call_mem_read (base1 + Forms.AddSubExtend.regValue ext sh v1)
        (base2 + Forms.AddSubExtend.regValue ext sh v2)
        (dbytes dsz) acc hel hrel
        (fun d => pr_setX Rt _ (pr_wbTail Rn false false (base1 + Forms.AddSubExtend.regValue ext sh v1)))
        (fun d => pr_setX Rt _ (pr_wbTail Rn false false (base2 + Forms.AddSubExtend.regValue ext sh v2)))
        (fun _ d1 d2 => pp_setX Rt _ _
          (pp_wbTail Rn false false (base1 + Forms.AddSubExtend.regValue ext sh v1)
            (base2 + Forms.AddSubExtend.regValue ext sh v2)))))

theorem regStoreProg_pair (dsz : Nat) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat) :
    ProgPairV2 (regStoreProg dsz Rn Rt Rm ext sh)
      (regStoreProg dsz Rn Rt Rm ext sh) := by
  unfold regStoreProg
  refine pp_peek_any _ _ fun v1 v2 => pp_bumps Forms.AddSubExtend.extendSites ?_
  unfold storeProg
  refine pp_bump 4546 (pp_bump 4547 (pp_accGPRProg .MemOp_STORE false true fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_storeDataProg dsz Rt false fun d1 d2 =>
        pp_call_mem_write (base1 + Forms.AddSubExtend.regValue ext sh v1)
          (base2 + Forms.AddSubExtend.regValue ext sh v2)
          (dbytes dsz) acc (Sail.BitVec.castWidth d1) (Sail.BitVec.castWidth d2) hel hrel
          (fun _ => pr_wbTail Rn false false (base1 + Forms.AddSubExtend.regValue ext sh v1))
          (fun _ => pr_wbTail Rn false false (base2 + Forms.AddSubExtend.regValue ext sh v2))
          (fun _ => pp_wbTail Rn false false (base1 + Forms.AddSubExtend.regValue ext sh v1)
            (base2 + Forms.AddSubExtend.regValue ext sh v2))))

theorem regDecode_pair (ok b : Bool) (ks : List Nat) {k1 k2 : Prog} (hk : ProgPairV2 k1 k2) :
    ProgPairV2 (regDecode ok b ks k1) (regDecode ok b ks k2) := by
  unfold regDecode; split
  · exact pp_bumps ks (pp_eodW b hk)
  · exact pp_eodW b pp_undefProg

theorem pairLoadProg_pair (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5)
    (offset : BitVec 64) (post wb wbU rtU tc : Bool) :
    ProgPairV2 (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc)
      (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc) := by
  unfold pairLoadProg
  refine pp_bump 4456 (pp_bump 4457 (pp_bump 4458 (pp_accGPRProg .MemOp_LOAD false tc fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_test_pub (fun _ _ h => by simp only [uc_featureAt_eq .FEAT_LSE2 h]) ?_ ?_)))
  · exact pp_call_mem_readP (if !post then base1 + offset else base1)
      (if !post then base2 + offset else base2) (pbytes2 dsz) acc true hel hrel
      (fun full => pr_bigEndProg fun be => pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
      (fun full => pr_bigEndProg fun be => pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
      (fun _ full1 full2 => pp_bigEndProg fun be =>
        pp_setPair dsz signed rtU Rt Rt2 _ _ _ _ (pp_wbTail Rn wb wbU _ _))
  · exact pp_call_mem_read (BitVec.addInt (if !post then base1 + offset else base1) 0)
      (BitVec.addInt (if !post then base2 + offset else base2) 0) (pbytes dsz) acc hel hrel
      (fun d1 => pr_call_mem_read _ _ acc hel hrel fun d2 =>
        pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
      (fun d1 => pr_call_mem_read _ _ acc hel hrel fun d2 =>
        pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
      (fun _ d1a d1b => pp_call_mem_read
        (BitVec.addInt (if !post then base1 + offset else base1) (pbytes dsz))
        (BitVec.addInt (if !post then base2 + offset else base2) (pbytes dsz)) (pbytes dsz) acc hel hrel
        (fun d2 => pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
        (fun d2 => pr_setPair dsz signed rtU Rt Rt2 _ _ (pr_wbTail Rn wb wbU _))
        (fun _ d2a d2b => pp_setPair dsz signed rtU Rt Rt2 _ _ _ _ (pp_wbTail Rn wb wbU _ _)))

theorem pairStoreProg_pair (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    ProgPairV2 (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc)
      (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc) := by
  unfold pairStoreProg
  refine pp_bump 4456 (pp_bump 4457 (pp_bump 4458 (pp_accGPRProg .MemOp_STORE false tc fun acc hel hrel =>
    pp_baseProg Rn fun base1 base2 =>
      pp_storeDataProg dsz Rt (rtU && Rt.toNat == Rn.toNat) fun d1a d1b =>
        pp_storeDataProg dsz Rt2 (rtU && Rt2.toNat == Rn.toNat) fun d2a d2b =>
          pp_test_pub (fun _ _ h => uc_featureAt_eq .FEAT_LSE2 h) ?_ ?_)))
  · exact pp_bump 4459 (pp_bigEndProg fun be =>
      pp_call_mem_writeP (if !post then base1 + offset else base1)
        (if !post then base2 + offset else base2) (pbytes2 dsz) acc true _ _ hel hrel
        (fun _ => pr_wbTail Rn wb wbU _) (fun _ => pr_wbTail Rn wb wbU _)
        (fun _ => pp_wbTail Rn wb wbU _ _))
  · exact pp_call_mem_write (BitVec.addInt (if !post then base1 + offset else base1) 0)
      (BitVec.addInt (if !post then base2 + offset else base2) 0) (pbytes dsz) acc _ _ hel hrel
      (fun _ => pr_call_mem_write _ _ acc _ hel hrel (fun _ => pr_wbTail Rn wb wbU _))
      (fun _ => pr_call_mem_write _ _ acc _ hel hrel (fun _ => pr_wbTail Rn wb wbU _))
      (fun _ => pp_call_mem_write (BitVec.addInt (if !post then base1 + offset else base1) (pbytes dsz))
        (BitVec.addInt (if !post then base2 + offset else base2) (pbytes dsz)) (pbytes dsz) acc _ _ hel hrel
        (fun _ => pr_wbTail Rn wb wbU _) (fun _ => pr_wbTail Rn wb wbU _)
        (fun _ => pp_wbTail Rn wb wbU _ _))

theorem pairOverlap_pair (overlap : Bool) {k1 k2 : PairAction → Prog}
    (hk : ∀ a, ProgPairV2 (k1 a) (k2 a)) :
    ProgPairV2 (pairOverlap overlap k1) (pairOverlap overlap k2) := by
  unfold pairOverlap; split
  · exact pp_choose 1197 (.range 0 2) (show (0 : Int) ≤ 2 by decide) (undef_det_range 0 2) fun rank => hk (pairAction rank)
  · exact hk (.transfer false)

theorem ldpOverlap_pair (b overlap : Bool) {k1 k2 : Bool → Prog}
    (hk : ∀ rtU, ProgPairV2 (k1 rtU) (k2 rtU)) :
    ProgPairV2 (ldpOverlap b overlap k1) (ldpOverlap b overlap k2) := by
  unfold ldpOverlap; split
  · refine pp_choose 1197 (.range 0 2) (show (0 : Int) ≤ 2 by decide) (undef_det_range 0 2) fun v => ?_
    split
    · exact pp_eodW b pp_nopProg
    · exact pp_eodW b pp_undefProg
    · exact pp_eodW b (hk true)
  · exact pp_eodW b (hk false)

theorem pairOverlapLD_pair (b ovWB ovLDP wb0 : Bool) {k1 k2 : Bool → Bool → Bool → Prog}
    (hk : ∀ rtU wbU wb, ProgPairV2 (k1 rtU wbU wb) (k2 rtU wbU wb)) :
    ProgPairV2 (pairOverlapLD b ovWB ovLDP wb0 k1) (pairOverlapLD b ovWB ovLDP wb0 k2) := by
  unfold pairOverlapLD; split
  · refine pp_choose 1208 (.range 0 3) (show (0 : Int) ≤ 3 by decide) (undef_det_range 0 3) fun v => ?_
    split
    · exact pp_eodW b pp_nopProg
    · exact pp_eodW b pp_undefProg
    · exact ldpOverlap_pair b ovLDP fun rtU => hk rtU true wb0
    · exact ldpOverlap_pair b ovLDP fun rtU => hk rtU false false
  · exact ldpOverlap_pair b ovLDP fun rtU => hk rtU false wb0

theorem casSingleProg_pair (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) :
    ProgPairV2 (casSingleProg acquire release dsz regsize Rn Rs Rt)
      (casSingleProg acquire release dsz regsize Rn Rs Rt) := by
  unfold casSingleProg accAtomicOpProg
  refine pp_bump 4027 (pp_accDescProg (fun D _ _ h => uc_accAtomicOp0_eq _ _ _ _ D h)
    (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
    pp_peek_any _ _ fun cmp1 cmp2 =>
      pp_peek_any _ _ fun new1 new2 =>
        pp_baseProg Rn fun addr1 addr2 =>
          pp_call_mem_atomic addr1 addr2 cmp1 new1 cmp2 new2 acc hel hrel
            (fun d1 d2 D' u1 u2 t1 t2 hlow h1 h2 =>
              setX_speExtendedTail_pure Rs _ _ _ _ _ _ D' u1 u2 t1 t2 hlow h1 h2)
            (fun d u t h => setX_speExtendedTail_events Rs _ _ _ _ _ u t h)
            (fun d u t h => setX_speExtendedTail_events Rs _ _ _ _ _ u t h))

theorem atomicLdProg_pair (acquire release isLoad : Bool) (op : MemAtomicOp) (dsz regsize : Nat)
    (Rn Rs Rt : BitVec 5) :
    ProgPairV2 (atomicLdProg acquire release isLoad op dsz regsize Rn Rs Rt)
      (atomicLdProg acquire release isLoad op dsz regsize Rn Rs Rt) := by
  unfold atomicLdProg accAtomicOpProg
  refine pp_bump 4367 (pp_accDescProg (fun D _ _ h => uc_accAtomicOp0_eq _ _ _ _ D h)
    (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
    pp_peek_any _ _ fun val1 val2 =>
      pp_baseProg Rn fun addr1 addr2 =>
        pp_choose 6 (.bits dsz) trivial (undef_det_bits dsz) fun cmp =>
          pp_call_mem_atomic addr1 addr2 cmp val1 cmp val2 acc hel hrel
            (fun d1 d2 D' u1 u2 t1 t2 hlow h1 h2 => by
              by_cases hrt : (Rt.toNat != 31 : Bool) = true
              · simp only [hrt, ↓reduceIte] at h1 h2
                exact setX_speExtendedTail_pure Rt _ _ _ _ _ _ D' u1 u2 t1 t2 hlow h1 h2
              · simp only [hrt] at h1 h2
                exact speExtendedTail_pure _ _ _ _ D' u1 u2 t1 t2 hlow h1 h2)
            (fun d u t h => by
              by_cases hrt : (Rt.toNat != 31 : Bool) = true
              · simp only [hrt, ↓reduceIte] at h
                exact setX_speExtendedTail_events Rt _ _ _ _ _ u t h
              · simp only [hrt] at h
                exact speExtendedTail_events _ _ _ _ u t h)
            (fun d u t h => by
              by_cases hrt : (Rt.toNat != 31 : Bool) = true
              · simp only [hrt, ↓reduceIte] at h
                exact setX_speExtendedTail_events Rt _ _ _ _ _ u t h
              · simp only [hrt] at h
                exact speExtendedTail_events _ _ _ _ u t h))

theorem swpSingleProg_pair (acquire release : Bool) (dsz regsize : Nat) (Rn Rs Rt : BitVec 5) :
    ProgPairV2 (swpSingleProg acquire release dsz regsize Rn Rs Rt)
      (swpSingleProg acquire release dsz regsize Rn Rs Rt) := by
  unfold swpSingleProg accAtomicOpProg
  refine pp_bump 5017 (pp_accDescProg (fun D _ _ h => uc_accAtomicOp0_eq _ _ _ _ D h)
    (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
    pp_baseProg Rn fun addr1 addr2 =>
      pp_peek_any _ _ fun val1 val2 =>
        pp_choose 6 (.bits dsz) trivial (undef_det_bits dsz) fun cmp =>
          pp_call_mem_atomic addr1 addr2 cmp val1 cmp val2 acc hel hrel
            (fun d1 d2 D' u1 u2 t1 t2 hlow h1 h2 =>
              setX_speExtendedTail_pure Rt _ _ _ _ _ _ D' u1 u2 t1 t2 hlow h1 h2)
            (fun d u t h => setX_speExtendedTail_events Rt _ _ _ _ _ u t h)
            (fun d u t h => setX_speExtendedTail_events Rt _ _ _ _ _ u t h))

theorem featGuardProg_pair (feat : Feature) {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (featGuardProg feat p1) (featGuardProg feat p2) := by
  unfold featGuardProg
  exact pp_test_pub (fun _ _ h => uc_featureAt_eq feat h) hp pp_raise

theorem lseBumpEodProg_pair (bti : Bool) (site : Nat) {p1 p2 : Prog} (hp : ProgPairV2 p1 p2) :
    ProgPairV2 (lseBumpEodProg bti site p1) (lseBumpEodProg bti site p2) := by
  unfold lseBumpEodProg
  exact pp_test_pub (fun _ _ h => uc_featureAt_eq .FEAT_LSE h)
    (pp_bump site (pp_eodW bti hp)) (pp_eodW bti pp_raise)

theorem orderedLoadProg_pair (dsz regsize : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) :
    ProgPairV2 (orderedLoadProg dsz regsize limitedordered Rn Rt)
      (orderedLoadProg dsz regsize limitedordered Rn Rt) := by
  unfold orderedLoadProg
  refine pp_bump 4430 (pp_bump 4431 (pp_bump 4432 ?_))
  split
  · unfold accLORProg
    exact pp_accDescProg (fun D _ _ h => uc_accLOR0_eq _ _ D h)
      (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
      pp_baseProg Rn fun addr1 addr2 =>
        pp_call_mem_read addr1 addr2 (dbytes dsz) acc hel hrel
          (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
          (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
          (fun _ d1 d2 => pp_setX Rt _ _ (pp_speExtendedTail _ _ _ _))
  · unfold accAcqRelProg
    exact pp_accDescProg (fun D _ _ h => uc_accAcqRel0_eq _ _ D h)
      (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
      pp_baseProg Rn fun addr1 addr2 =>
        pp_call_mem_read addr1 addr2 (dbytes dsz) acc hel hrel
          (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
          (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
          (fun _ d1 d2 => pp_setX Rt _ _ (pp_speExtendedTail _ _ _ _))

theorem orderedStoreProg_pair (dsz : Nat) (limitedordered : Bool) (Rn Rt : BitVec 5) (offset : Int) :
    ProgPairV2 (orderedStoreProg dsz limitedordered Rn Rt offset)
      (orderedStoreProg dsz limitedordered Rn Rt offset) := by
  unfold orderedStoreProg
  refine pp_bump 4430 (pp_bump 4431 (pp_bump 4432 ?_))
  split
  · unfold accLORProg
    exact pp_accDescProg (fun D _ _ h => uc_accLOR0_eq _ _ D h)
      (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
      pp_baseProg Rn fun addr1 addr2 =>
        pp_peek_any _ _ fun d1 d2 =>
          pp_call_mem_write (BitVec.addInt addr1 offset) (BitVec.addInt addr2 offset)
            (dbytes dsz) acc (Sail.BitVec.castWidth d1) (Sail.BitVec.castWidth d2) hel hrel
            (fun _ => pr_speExtendedTail _ _ _ _) (fun _ => pr_speExtendedTail _ _ _ _)
            (fun _ => pp_speExtendedTail _ _ _ _)
  · unfold accAcqRelProg
    exact pp_accDescProg (fun D _ _ h => uc_accAcqRel0_eq _ _ D h)
      (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
      pp_baseProg Rn fun addr1 addr2 =>
        pp_peek_any _ _ fun d1 d2 =>
          pp_call_mem_write (BitVec.addInt addr1 offset) (BitVec.addInt addr2 offset)
            (dbytes dsz) acc (Sail.BitVec.castWidth d1) (Sail.BitVec.castWidth d2) hel hrel
            (fun _ => pr_speExtendedTail _ _ _ _) (fun _ => pr_speExtendedTail _ _ _ _)
            (fun _ => pp_speExtendedTail _ _ _ _)

theorem exclLoadSingleProg_pair (acqrel : Bool) (dsz regsize : Nat) (Rn Rt : BitVec 5) :
    ProgPairV2 (exclLoadSingleProg acqrel dsz regsize Rn Rt)
      (exclLoadSingleProg acqrel dsz regsize Rn Rt) := by
  unfold exclLoadSingleProg accExLDSTProg
  refine pp_bump 4435 (pp_bump 4436 (pp_accDescProg (fun D _ _ h => uc_accExLDST0_eq _ _ _ D h)
    (fun _ _ h => h) (fun _ r hs ht => ⟨.inl rfl, hs, (show IsaWitness.Std.Mem.tmeFlag r = false by simp [IsaWitness.Std.Mem.tmeFlag, ht]), rfl, rfl, rfl, rfl, rfl⟩) fun acc hel hrel =>
    pp_baseProg Rn fun addr1 addr2 =>
      pp_call_setExcl_then_read addr1 addr2 (dbytes dsz) acc hel hrel
        (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
        (fun d => pr_setX Rt _ (pr_speExtendedTail _ _ _ _))
        (fun _ d1 d2 => pp_setX Rt _ _ (pp_speExtendedTail _ _ _ _))))

/-! ## 4. Exclusive stores (`STXR`, `STLXR`) with `exclStoreObservedTrace` -/


private def ProgPairV2On (P : Regs → Regs → Prop) (p1 p2 : Prog) : Prop :=
  ∀ D s1 s2 t1 t2, P s1.regs s2.regs →
    DataMemFormEntry s1 → DataMemFormEntry s2 → LowEq D s1 s2 →
    p1.run s1 = .ok () t1 → p2.run s2 = .ok () t2 →
    (∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa) →
    dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2) →
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
    LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2

private theorem ppon_of_pp {P : Regs → Regs → Prop} {p1 p2 : Prog} (h : ProgPairV2 p1 p2) :
    ProgPairV2On P p1 p2 :=
  fun D s1 s2 t1 t2 _ => h D s1 s2 t1 t2

private theorem ppon_bump {P : Regs → Regs → Prop} (n : Nat) {k1 k2 : Prog}
    (hk : ProgPairV2On P k1 k2) : ProgPairV2On P (.bump n k1) (.bump n k2) :=
  fun D s1 s2 t1 t2 hP hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_bump] at h1 h2
    have hstep1 : DataMemStep s1 (bumpState n s1) := .inl (.pure_rm rfl rfl (by first | assumption | rfl))
    have hstep2 : DataMemStep s2 (bumpState n s2) := .inl (.pure_rm rfl rfl (by first | assumption | rfl))
    exact hk D (bumpState n s1) (bumpState n s2) t1 t2 hP
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_bump n hlow) h1 h2 hpub hva

private theorem ppon_skip {P : Regs → Regs → Prop} {ks : Regs → List Nat}
    (hks : ∀ r1 r2, UserContentRegsEq r1 r2 → ks r1 = ks r2) {k1 k2 : Prog}
    (hk : ProgPairV2On P k1 k2) : ProgPairV2On P (.skip ks k1) (.skip ks k2) :=
  fun D s1 s2 t1 t2 hP hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_skip] at h1 h2
    rw [← hks s1.regs s2.regs hlow.regs] at h2
    obtain ⟨hr1, hm1, he1⟩ := skipState_preserves_rme (ks s1.regs) s1
    obtain ⟨hr2, hm2, he2⟩ := skipState_preserves_rme (ks s1.regs) s2
    have hstep1 : DataMemStep s1 (skipState (ks s1.regs) s1) := .inl (.pure_rm hr1 hm1 (by first | assumption | rfl))
    have hstep2 : DataMemStep s2 (skipState (ks s1.regs) s2) := .inl (.pure_rm hr2 hm2 (by first | assumption | rfl))
    have hd1 : eventDelta s1 t1 = eventDelta (skipState (ks s1.regs) s1) t1 := by simp [eventDelta, he1]
    have hd2 : eventDelta s2 t2 = eventDelta (skipState (ks s1.regs) s2) t2 := by simp [eventDelta, he2]
    have hP' : P (skipState (ks s1.regs) s1).regs (skipState (ks s1.regs) s2).regs := by
      rw [hr1, hr2]; exact hP
    rw [hd1] at hpub hva ⊢; rw [hd2] at hva ⊢
    exact hk D _ _ t1 t2 hP'
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_skipState (ks s1.regs) hlow) h1 h2 hpub hva

private theorem ppon_choose {P : Regs → Regs → Prop} {α : Type} (n : Nat) (u : Undef α) (hu : u.Safe)
    (hdet : ∀ D l (a b : State) v1 v2, LowEq D a b →
      u.run l a = .ok v1 a → u.run l b = .ok v2 b → v1 = v2)
    {k1 k2 : α → Prog} (hk : ∀ v, ProgPairV2On P (k1 v) (k2 v)) :
    ProgPairV2On P (.choose n u k1) (.choose n u k2) :=
  fun D s1 s2 t1 t2 hP hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_choose] at h1 h2
    obtain ⟨v1, hv1⟩ := undef_pure u hu (nextLabel n s1) (bumpState n s1)
    obtain ⟨v2, hv2⟩ := undef_pure u hu (nextLabel n s2) (bumpState n s2)
    have hnl : nextLabel n s1 = nextLabel n s2 := by
      have hr := hlow.rest; cases s1; cases s2; cases hr; rfl
    have hv : v1 = v2 := hdet D (nextLabel n s1) (bumpState n s1) (bumpState n s2) v1 v2 (lowEq_bump n hlow) hv1 (by rw [hnl]; exact hv2)
    subst hv
    rw [hv1] at h1; rw [hv2] at h2
    have hstep1 : DataMemStep s1 (bumpState n s1) := .inl (.pure_rm rfl rfl (by first | assumption | rfl))
    have hstep2 : DataMemStep s2 (bumpState n s2) := .inl (.pure_rm rfl rfl (by first | assumption | rfl))
    exact hk v1 D (bumpState n s1) (bumpState n s2) t1 t2 hP
      (hent1.afterReach (.step hstep1 (.refl _))) (hent2.afterReach (.step hstep2 (.refl _)))
      (lowEq_bump n hlow) h1 h2 hpub hva

private theorem ppon_test_noOk_t {P : Regs → Regs → Prop} (c1 c2 : State → Bool) {t1 t2 e1 e2 : Prog}
    (ht1 : ∀ s u, t1.run s ≠ .ok () u) (ht2 : ∀ s u, t2.run s ≠ .ok () u)
    (he : ProgPairV2On P e1 e2) :
    ProgPairV2On P (.test c1 t1 e1) (.test c2 t2 e2) :=
  fun D s1 s2 u1 u2 hP hent1 hent2 hlow h1 h2 hpub hva => by
    rw [Prog.run_test] at h1 h2
    split at h1
    · exact (ht1 s1 u1 h1).elim
    · split at h2
      · exact (ht2 s2 u2 h2).elim
      · exact he D s1 s2 u1 u2 hP hent1 hent2 hlow h1 h2 hpub hva

private theorem ppon_eodW {P : Regs → Regs → Prop} (b : Bool) {k1 k2 : Prog}
    (hk : ProgPairV2On P k1 k2) : ProgPairV2On P (EodCases.eodW b k1) (EodCases.eodW b k2) := by
  cases b with
  | false => exact hk
  | true =>
    unfold EodCases.eodW EodCases.bteCall
    refine ppon_test_noOk_t _ _ (fun s u h => ?_) (fun s u h => ?_) hk
    · rw [Prog.run_call] at h; split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h
    · rw [Prog.run_call] at h; split at h
      · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact branchTargetException_noOk _ s v w oc
      · cases h

private theorem ppon_cuStep {P : Regs → Regs → Prop} (site : Nat) (overlap bti : Bool)
    {k1 k2 : Bool → Prog} (hk : ∀ unk, ProgPairV2On P (k1 unk) (k2 unk)) :
    ProgPairV2On P (cuStep site overlap bti k1) (cuStep site overlap bti k2) := by
  unfold cuStep; split
  · refine ppon_choose site (.range 0 2) (show (0 : Int) ≤ 2 by decide) (undef_det_range 0 2) fun rank => ?_
    cases pairAction rank with
    | transfer unk => exact hk unk
    | stop => exact ppon_of_pp (pp_eodW bti pp_raise)
    | undefined => exact ppon_of_pp (pp_eodW bti pp_raise)
  · exact hk false

private theorem ppon_exclBaseProg (Rn : BitVec 5) (rn_unknown : Bool)
    {k1 k2 : BitVec 64 → Prog} (hk : ∀ addr, ProgPairV2 (k1 addr) (k2 addr)) :
    ProgPairV2On (fun r1 r2 => exclBaseAddr Rn r1 = exclBaseAddr Rn r2)
      (exclBaseProg Rn rn_unknown k1) (exclBaseProg Rn rn_unknown k2) := by
  unfold exclBaseProg
  split
  · rename_i hrn
    unfold baseProg; simp only [hrn, ↓reduceIte]
    unfold spCheckProg
    refine ppon_bump 1352 (ppon_skip (fun _ _ h => by simp only [uc_regime0Sites_eq h]) ?_)
    refine ppon_test_noOk_t _ _
      (fun s u h => by
        rw [Prog.run_call] at h; split at h
        · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact spAlignmentFault_noOk s v w oc
        · cases h)
      (fun s u h => by
        rw [Prog.run_call] at h; split at h
        · rename_i v w oc; dsimp only [Call.run, Exc.run] at oc; exact spAlignmentFault_noOk s v w oc
        · cases h) ?_
    exact fun D s1 s2 t1 t2 hP hent1 hent2 hlow h1 h2 hpub hva => by
      rw [Prog.run_peek] at h1 h2
      have hsp : s1.regs.SP_EL0 = s2.regs.SP_EL0 := by
        simpa [exclBaseAddr, hrn] using hP
      rw [← hsp] at h2
      exact hk s1.regs.SP_EL0 D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva
  · rename_i hrn
    split
    · exact ppon_of_pp (pp_choose 6 (.bits 64) trivial (undef_det_bits 64) hk)
    · unfold baseProg; simp only [hrn, ↓reduceIte]
      exact fun D s1 s2 t1 t2 hP hent1 hent2 hlow h1 h2 hpub hva => by
        rw [Prog.run_peek] at h1 h2
        have haddr : rd64 Rn s1.regs = rd64 Rn s2.regs := by
          simpa [exclBaseAddr, hrn] using hP
        rw [← haddr] at h2
        exact hk (rd64 Rn s1.regs) D s1 s2 t1 t2 hent1 hent2 hlow h1 h2 hpub hva

theorem exclStoreSingleProg_pair (acqrel : Bool) (dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt : BitVec 5) (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hobs : exclStoreObservedTrace (exclBaseAddr Rn s1.regs) (dbytes dsz) =
            exclStoreObservedTrace (exclBaseAddr Rn s2.regs) (dbytes dsz))
    (hent1 : DataMemFormEntry s1) (hent2 : DataMemFormEntry s2) (hlow : LowEq D s1 s2)
    (h1 : (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt).run s1 = .ok () t1)
    (h2 : (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt).run s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
    LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hea : exclBaseAddr Rn s1.regs = exclBaseAddr Rn s2.regs :=
    (exclStoreAttempt_inj (List.cons.inj hobs).1).1
  have hmain : ProgPairV2On (fun r1 r2 => exclBaseAddr Rn r1 = exclBaseAddr Rn r2)
      (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt)
      (exclStoreSingleProg acqrel dsz rn_unknown rt_unknown Rn Rs Rt) := by
    unfold exclStoreSingleProg accExLDSTProg accDescProg
    refine ppon_bump 4435 (ppon_bump 4436 (ppon_choose 769 (.model .AccessDescriptor) adDraw_pure
      undef_det_accessDescriptor fun ad => ppon_skip (fun _ _ h => uc_accSites_eq h) ?_))
    exact fun D' a1 a2 u1 u2 hP ha1 ha2 hl o1 o2 hp hv => by
      rw [Prog.run_peek] at o1 o2
      have heq := uc_accExLDST0_eq .MemOp_STORE acqrel (Rn.toNat != 31) ad hl.regs
      rw [← heq] at o2
      let acc := accExLDST0 .MemOp_STORE acqrel (Rn.toNat != 31) ad a1.regs
      have hel : acc.el = EL0 := ha1.release.ctrl.atEL0
      have hrel : isReleaseAccType acc := ⟨.inl rfl, ha1.release.ctrl.secNS, (show IsaWitness.Std.Mem.tmeFlag a1.regs = false by simp [IsaWitness.Std.Mem.tmeFlag, ha1.release.ctrl.tmeOff]), rfl, rfl, rfl, rfl, rfl⟩
      refine (ppon_exclBaseProg Rn rn_unknown fun addr => ?_) D' a1 a2 u1 u2 hP ha1 ha2 hl o1 o2 hp hv
      have htail : ∀ d1 d2 : BitVec dsz,
          ProgPairV2
            (.call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
              if pass then
                .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d1))) fun _ =>
                .choose 2887 (.bits 1) fun status =>
                  setX Rs (Sail.BitVec.zeroExtend status 64)
                    (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
              else
                speSetDataVATail addr
                  (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
                    (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)))
            (.call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
              if pass then
                .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d2))) fun _ =>
                .choose 2887 (.bits 1) fun status =>
                  setX Rs (Sail.BitVec.zeroExtend status 64)
                    (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
              else
                speSetDataVATail addr
                  (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
                    (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))) := fun d1 d2 =>
        pp_call_exclPass addr (dbytes dsz)
          (fun pass => by
            cases pass
            · exact pr_speSetDataVATail addr (pr_setX Rs _ (pr_speExtendedTail _ _ _ _))
            · exact pr_call_mem_write addr (dbytes dsz) acc _ hel hrel
                (fun _ => pr_choose 2887 (.bits 1) trivial fun _ => pr_setX Rs _ (pr_speExtendedTail _ _ _ _)))
          (fun pass => by
            cases pass
            · exact pr_speSetDataVATail addr (pr_setX Rs _ (pr_speExtendedTail _ _ _ _))
            · exact pr_call_mem_write addr (dbytes dsz) acc _ hel hrel
                (fun _ => pr_choose 2887 (.bits 1) trivial fun _ => pr_setX Rs _ (pr_speExtendedTail _ _ _ _)))
          (fun pass => by
            cases pass
            · exact pp_speSetDataVATail addr addr (pp_setX Rs _ _ (pp_speExtendedTail _ _ _ _))
            · exact pp_call_mem_write addr addr (dbytes dsz) acc _ _ hel hrel
                (fun _ => pr_choose 2887 (.bits 1) trivial fun _ => pr_setX Rs _ (pr_speExtendedTail _ _ _ _))
                (fun _ => pr_choose 2887 (.bits 1) trivial fun _ => pr_setX Rs _ (pr_speExtendedTail _ _ _ _))
                (fun _ => pp_choose 2887 (.bits 1) trivial (undef_det_bits 1) fun _ =>
                  pp_setX Rs _ _ (pp_speExtendedTail _ _ _ _)))
      split
      · exact pp_choose 6 (.bits dsz) trivial (undef_det_bits dsz) fun d => htail d d
      · exact pp_peek_any _ _ htail
  exact hmain D s1 s2 t1 t2 hea hent1 hent2 hlow h1 h2 hpub hva

theorem exclStoreCUProg_pair (bti acqrel : Bool) (dsz : Nat) (Rn Rs Rt : BitVec 5)
    (D : Nat → Prop) (s1 s2 t1 t2 : State)
    (hobs : exclStoreObservedTrace (exclBaseAddr Rn s1.regs) (dbytes dsz) =
            exclStoreObservedTrace (exclBaseAddr Rn s2.regs) (dbytes dsz))
    (hent1 : DataMemFormEntry s1) (hent2 : DataMemFormEntry s2) (hlow : LowEq D s1 s2)
    (h1 : (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s1 = .ok () t1)
    (h2 : (exclStoreCUProg bti acqrel dsz Rn Rs Rt).run s2 = .ok () t2)
    (hpub : ∀ pa ∈ nonDataReadBytesV2 (eventDelta s1 t1), ¬ D pa)
    (hva : dataVATraceV2 (eventDelta s1 t1) = dataVATraceV2 (eventDelta s2 t2)) :
    (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
    LowEq (fun pa => D pa ∨ pa ∈ contentWrittenBytes (eventDelta s1 t1)) t1 t2 := by
  have hea : exclBaseAddr Rn s1.regs = exclBaseAddr Rn s2.regs :=
    (exclStoreAttempt_inj (List.cons.inj hobs).1).1
  have hmain : ProgPairV2On (fun r1 r2 => exclBaseAddr Rn r1 = exclBaseAddr Rn r2)
      (exclStoreCUProg bti acqrel dsz Rn Rs Rt)
      (exclStoreCUProg bti acqrel dsz Rn Rs Rt) := by
    unfold exclStoreCUProg
    refine ppon_cuStep 1193 _ bti fun rt_unk => ppon_cuStep 1190 _ bti fun rn_unk =>
      ppon_eodW bti fun D' a1 a2 u1 u2 hP ha1 ha2 hl o1 o2 hp hv =>
        exclStoreSingleProg_pair acqrel dsz rn_unk rt_unk Rn Rs Rt D' a1 a2 u1 u2
          (by rw [hP]) ha1 ha2 hl o1 o2 hp hv
  exact hmain D s1 s2 t1 t2 hea hent1 hent2 hlow h1 h2 hpub hva

end IsaWitness.Std.Leak.Rel2
end
