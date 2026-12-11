/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S7Complete
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Proof.S3DataMemCtl
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import Sail.AbstractRealRat
import IsaWitness.Std.Cycle.Proof.S4Fetch
import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase

/-!
# S3 parts: satisfiability of the part hypotheses

The S3 base hypotheses (`S3HypBase`; all but data-memory backing) hold at the ADD (immediate) pilot's mapped reference state, with an inventory holding the
ADD witness: the fetch translation is `.mapped` and every mapped alternative fetches the ADD word. The real-run
chain to the pre-decode state (`ReachExec`) is the pilot's chain (its RESET check is a no-op, checked by kernel).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000

private noncomputable def wInv : InventoryWitnesses := by
  classical
  exact fun f => if hf : f = addImmForm then some (hf ▸ Add.witness) else none

private theorem wInv_add : wInv addImmForm = some Add.witness := by
  first | (simp [wInv]; done) | (simp [wInv]; exact rfl)

private theorem wHyp : PilotAddImmHyp (witState witMemMapped) witAddFields := {
  ready := witState_userReadyCycle witMemMapped
  btt := witRegs_btt
  scope := witMapped_fetchScope
  nonSecure := ((UserView.cycleExecReady_iff _).mp
    (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
      ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  noBti := rfl
  wordAtPC := witMapped_wordAtPC
  noPendingInt := witMapped_noPendingInt
}

private theorem classifyForm_of_classify {inv : InventoryWitnesses} {w : BitVec 32} {d : DecodedForm inv}
    (h : classify inv w = some d) : classifyForm w = some d.form := by
  unfold classify at h
  split at h
  · contradiction
  · rename_i f hf
    split at h
    · contradiction
    · split at h
      · injection h with hd
        subst hd
        exact hf
      · contradiction

private def altGood (alt : Translate.Alt) : Bool :=
  match alt.outcome, alt.update with
  | .ok pa _ _ _, none => pa == 0x4000
  | _, _ => false

private theorem altGood_spec {alt : Translate.Alt} (h : altGood alt = true) :
    ∃ a g p, alt.outcome = .ok 0x4000 a g p ∧ alt.update = none := by
  obtain ⟨o, u⟩ := alt
  cases o with
  | ok pa a g p =>
    cases u with
    | none =>
      simp only [altGood, beq_iff_eq] at h
      subst h
      exact ⟨a, g, p, rfl, rfl⟩
    | some _ => simp [altGood] at h
  | _ => simp [altGood] at h

private theorem wAlts_good :
    (translate witMappedCfg (memOf (witState witMemMapped)) (accessOf witMappedAcc true) 0x4000#64).alts.all
      altGood = true := by
  rw [witMappedAccess, memOf_witMapped]
  decide +kernel

private theorem wWord :
    readWordLE (applyUpdate witMappedCfg.ee (witState witMemMapped).mem none) 0x4000 = Add.encode witAddFields := by
  have hm : ∀ a, (witState witMemMapped).mem.getD a (0 : BitVec 8) = (lookupEntries mappedEntries a).getD 0 :=
    fun a => congrFun memOf_witMapped a
  show readWordLE (witState witMemMapped).mem 0x4000 = Add.encode witAddFields
  simp only [readWordLE, hm]
  decide +kernel

private theorem wMemPremises : Mem.Store.MemPremises (witState witMemMapped) where
  lse2 := by decide +kernel
  noMTE2 := by decide +kernel
  noAlignCheck := by decide +kernel

private theorem wClassify : ∃ d, classify wInv (Add.encode witAddFields) = some d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, d, _, _, _, _, _, _, _, hClass, _⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  exact ⟨d, hClass⟩

/-- Non-vacuity of `S3HypBase.esbCfg`'s consequent (the pilot fetches ADD, so the field itself holds vacuously there):
the default register file has `PSTATE.A = 0`, `vESB` inactive and `EDSCR.INTdis = 0b00`. -/
theorem esbCfg_consequent_sat : ∃ r : Regs, r.PSTATE.A = 0#1 ∧ VEsbActive r = false ∧
    _get_EDSCR_Type_INTdis (Register._EDSCR.get r) = 0b00#2 :=
  ⟨default, by decide, by decide, by decide⟩

private theorem wS3HypBase : S3HypBase wInv (witState witMemMapped) witMappedCfg witMappedAcc where
  ready := witState_userReadyCycle witMemMapped
  hacc := witMappedAcc_eq
  tr := .mapped witMapped_inScope wMemPremises (by
    intro alt halt
    obtain ⟨a, g, p, hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    refine ⟨0x4000, a, g, p, hout, ?_, by decide, ?_⟩
    · intro i hi
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel
    · intro i hi
      rw [hupd]
      show ((insertEntries mappedEntries ∅).get? _).isSome = true
      rw [insertEntries_get?_empty]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide)
  witnessed := by
    intro alt halt pa a g p hok f hf
    obtain ⟨a', g', p', hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    rw [hout] at hok
    injection hok with hpa
    subst hpa
    rw [hupd, wWord] at hf
    obtain ⟨d, hClass⟩ := wClassify
    rw [classifyForm_of_classify hClass] at hf
    injection hf with hfd
    subst hfd
    rw [d.inInv]
    rfl
  classified := by
    intro alt halt pa a g p hok
    obtain ⟨a', g', p', hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    rw [hout] at hok
    injection hok with hpa
    subst hpa
    rw [hupd, wWord]
    obtain ⟨d, hClass⟩ := wClassify
    rw [classifyForm_of_classify hClass]
    exact Option.some_ne_none _
  noResidual := by
    show (translate witMappedCfg (memOf (witState witMemMapped)) (accessOf witMappedAcc true) 0x4000#64).residuals = []
    rw [witMappedAccess, memOf_witMapped]
    decide +kernel
  noLdxpDefect := by
    intro alt halt pa a g p hok
    obtain ⟨a', g', p', hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    rw [hout] at hok
    injection hok with hpa
    subst hpa
    rw [hupd, wWord]
    decide +kernel
  noStep := rfl
  hnoReset := witRegs_btt
  hnoIllegal := rfl
  syncCfg := witRegs_syncCfg
  nonSecure := ((UserView.cycleExecReady_iff _).mp
    (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
      ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  ls64Out := fun h => by
    have h0 : featureAt witRegs .FEAT_LS64 = false :=
      witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact absurd (show featureAt witRegs .FEAT_LS64 = true from h) (by rw [h0]; decide)
  intCfg := ⟨witRegs_syncCfg.1,
    witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    by show featureAt witRegs .FEAT_RAS = true; rw [witFeats_get _ (by decide)]; decide⟩
  memCfg := wMemPremises
  gcsEnRes0 := fun _ => by decide
  el3SysTrapRes0 := ⟨fun _ => by decide, fun _ _ => by decide⟩
  invCanon := by
    intro f w hw
    by_cases hf : f = addImmForm
    · subst hf
      rw [wInv_add] at hw
      cases hw
      rfl
    · simp [wInv, hf] at hw
  ls64Dep := fun h => by rcases h with h | h <;> exact absurd h (by decide)
  noMteStoreOnly := by decide +kernel
  pmuUserOff := by unfold PerfUserAccessOff; decide +kernel
  mte4PAuth2 := fun h => absurd h (by decide +kernel)
  esbCfg := by
    intro alt halt pa a g p hok hesb
    obtain ⟨a', g', p', hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    rw [hout] at hok
    injection hok with hpa
    subst hpa
    rw [hupd, wWord] at hesb
    exact absurd hesb (by decide +kernel)
  noImpDefSys := by
    intro alt halt pa a g p hok
    obtain ⟨a', g', p', hout, hupd⟩ := altGood_spec (List.all_eq_true.mp wAlts_good alt halt)
    rw [hout] at hok
    injection hok with hpa
    subst hpa
    rw [hupd, wWord]
    decide +kernel

private noncomputable def wResetCheck : Bool :=
  match UserView.cycleDraws (witState witMemMapped) with
  | .ok req s0 =>
    match TakePendingInterrupts req s0 with
    | .ok false s1 => (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) == false
    | _ => false
  | _ => false

private theorem resetCheck_noop (s1 : State)
    (h : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false) :
    resetCheck s1 = .ok () s1 := by
  unfold resetCheck
  simp only [bind, EStateM.bind, PreSail.readReg_apply]
  split
  · rename_i hc
    exact absurd hc (by
      change ¬ ((Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = true)
      rw [h]; decide)
  · rfl

public section

/-- **Satisfiability of `S3HypBase`** at a concrete mapped EL0 state (the ADD pilot state, inventory holding the ADD
witness): every hypothesis of `s3_topLevel_cycle_classified`. -/
theorem s3HypBase_sat : ∃ inv s c acc, S3HypBase inv s c acc :=
  ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, wS3HypBase⟩

/-- **Satisfiability of the chain premises** (`S3HypBase`, the real-run chain `ReachExec` to the pre-decode state, and a
classified fetched word): the hypothesis set of PartPrefix, PartFetch, PartMid and PartReadyExec at one state. -/
theorem s3_reachExec_sat :
    ∃ inv s c acc sF sX drawn w, ∃ d : DecodedForm inv,
      S3HypBase inv s c acc ∧ ReachExec s sF sX drawn w ∧ classify inv w = some d := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, _, _, _, d, _, hDraws, hPend, hPref, hAddr, hPcAddr,
    hFetch, hClass, _, hMid, _⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  have hchk : wResetCheck = true := by decide +kernel
  unfold wResetCheck at hchk
  rw [hDraws] at hchk
  simp only [hPend] at hchk
  have hbt : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false := by
    simpa using hchk
  have hreset := resetCheck_noop s1 hbt
  rw [hPcAddr] at hAddr hFetch
  exact ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, sFetch, sMidPre, drawn, _, d, wS3HypBase,
    ⟨sAddr, ⟨req, s0, s1, s1, sPref, hDraws, hPend, hreset, hPref, hAddr⟩, hFetch, hMid⟩, hClass⟩

set_option maxHeartbeats 400000 in
/-- **The amended `.instr` branch from the ADD (immediate) pilot**, at any state satisfying the pilot's single-state
hypotheses: the cycle ends normally with `CycleOutcome.instr` (program run from the real pre-execute state). -/
theorem s3_instr_of_pilotHyp {real : Type} [SailReal real] (inv : InventoryWitnesses)
    (hinv : inv addImmForm = some Add.witness) (x : Forms.AddSubImm.Fields) (s : State) (h : PilotAddImmHyp s x) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcome real inv s t := by
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, sFetch, sMidPre, sMidPost, _, t, d, c, hDraws, hPend, hPref, hAddr,
    hPcAddr, hFetch, hClass, hForm, hMid, hc, hctx, _, hrun, _, _, _, hTop, _, hEl, hEoiMid⟩ :=
    pilot_addImm_topLevel_clean (real := real) inv hinv x s h
  -- the RESET check is a no-op (the interrupt decision keeps the registers)
  have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
    have hSame1 := takePending_false_same h.ready.aarch64 (cycleDraws_state hDraws ▸ hPend)
    rw [hSame1.1]; exact h.btt
  have hBttBeq : (Register.Branchtypetaken.get s1.regs == BranchType.BranchType_RESET) = false := by
    change (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false
    cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
  have hreset := resetCheck_noop s1 hBttBeq
  -- the virtual fetch from the cycle start
  obtain ⟨sF0, _, _, _, hF0, _⟩ := s4_fetchInstr_mapped s h.scope (Add.encode x) h.wordAtPC
  rw [hPcAddr] at hAddr hFetch
  -- the decoded form is the ADD witness at fields x
  rcases d with ⟨f, W, hinvW, fields⟩
  simp only at hForm
  subst hForm
  have hW : W = Add.witness := Option.some.inj (hinvW.symm.trans hinv)
  subst hW
  have hfx : fields = x := Add.witness.spec.encode_inj (s7_classify_sound inv _ _ hClass)
  subst hfx
  have hreach : ReachFetch s sAddr drawn := ⟨req, s0, s1, s1, sPref, hDraws, hPend, hreset, hPref, hAddr⟩
  have hexec : ReachExec s sFetch sMidPre drawn (Add.encode fields) := ⟨sAddr, hreach, hFetch, hMid⟩
  refine ⟨t, hTop, ?_⟩
  exact CycleOutcome.instr (Add.encode fields) sF0 sMidPre sMidPre sMidPost ⟨addImmForm, Add.witness, hinvW, fields⟩
    c ⟨hc, hctx, Or.inl ⟨hClass, rfl⟩⟩ hF0 ⟨sFetch, drawn, hexec⟩ (Or.inl hrun) hEoiMid hEl

/-- **Satisfiability of the amended `.instr` branch on the counterexample state**: all S3 hypotheses hold, the
cycle starts with `__BranchTaken = true` (after a taken branch), and the cycle ends with `CycleOutcome.instr`. -/
theorem s3_instrA_sat (real : Type) [SailReal real] :
    ∃ inv s c acc t, S3HypBase inv s c acc ∧ Register.__BranchTaken.get s.regs = true ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcome real inv s t := by
  obtain ⟨t, hTop, hOut⟩ := s3_instr_of_pilotHyp (real := real) wInv wInv_add witAddFields (witState witMemMapped) wHyp
  exact ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, t, wS3HypBase, rfl, hTop, hOut⟩

/-! ### The LDXP defect word premise: controls -/

/-- Positive controls: `LDXP X0, X0, [X0]` and `LDAXP X1, X1, [X0]` (128-bit, `Rt = Rt2`). -/
theorem ldxpWord_pos : LdxpOverlap128Word 0xC87F0000#32 = true ∧ LdxpOverlap128Word 0xC87F8401#32 = true := by
  decide

/-- Negative controls: `Rt ≠ Rt2`; the 64-bit pair (`sz = 0`). (The pilot ADD word is the `noLdxpDefect` field of
the sat witness.) -/
theorem ldxpWord_neg : LdxpOverlap128Word 0xC87F0001#32 = false ∧ LdxpOverlap128Word 0x887F0000#32 = false := by
  decide

/-- On LDXP's own encoder the premise is exactly `sz = 1 ∧ Rt = Rt2`, the defect's condition. -/
theorem ldxpWord_encode (x : Forms.LoadStore.Exclusive.LDXP.Fields) :
    LdxpOverlap128Word (Forms.LoadStore.Exclusive.LDXP.encode x) = (x.sz == 1#1 && x.Rt == x.Rt2) := by
  obtain ⟨sz, rt2, rn, rt⟩ := x
  have hlo : (Forms.LoadStore.Exclusive.LDXP.encode ⟨sz, rt2, rn, rt⟩).extractLsb' 0 5 = rt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.LoadStore.Exclusive.LDXP.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hmid : (Forms.LoadStore.Exclusive.LDXP.encode ⟨sz, rt2, rn, rt⟩).extractLsb' 10 5 = rt2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.LoadStore.Exclusive.LDXP.encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have hhi : Forms.LoadStore.Exclusive.LDXP.encode ⟨sz, rt2, rn, rt⟩ &&& 0xFFFF0000#32 =
      0x887F0000#32 ||| (sz.setWidth 32 <<< 30) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Forms.LoadStore.Exclusive.LDXP.encode, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  simp only [LdxpOverlap128Word, hlo, hmid, hhi]
  have hs : sz = 0#1 ∨ sz = 1#1 := by bv_omega
  rcases hs with rfl | rfl <;> simp (config := {decide := true})



/-- **Negative control.** The pilot state satisfies `S3HypBase` but not the full `S3Hyp`: it is not data-memory
backed (a data read of VA `0x1000` lands on an unbacked byte). The full set is witnessed on the GB10 mapped state. -/
theorem pilot_not_s3Hyp : ∃ inv s c acc, S3HypBase inv s c acc ∧ ¬ S3Hyp inv s c acc :=
  ⟨wInv, witState witMemMapped, witMappedCfg, witMappedAcc, wS3HypBase, fun H =>
    S3DataMemCtl.pilot_not_dataMemoryBacked (by unfold S3DataMemCtl.pilotMappedState; exact H.hdataBacked)⟩

end

end IsaWitness.Std.Cycle.Proof
