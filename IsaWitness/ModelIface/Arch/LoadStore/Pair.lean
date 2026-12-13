/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

/-! # LOAD/STORE kit: general-register pairs (LDP, STP, LDPSW, LDNP, STNP)

`execute_aarch64_instrs_memory_pair_general_post_idx`: with FEAT_LSE2 (and not LDPSW) one paired
access of
`2 * dbytes` (`readP`/`writeP`), the halves ordered by `BigEndian`; otherwise two accesses.

* `bigEndian_run`: the EL0 `BigEndian` (draw 739, the EL0 regime's draws, then `SCTLR.E0E`), as
`bigEndProg`.
* `pairLoad_run` / `pairStore_run`: the execute as `pairLoadProg` / `pairStoreProg` (32/64-bit and
LDPSW; SP or
  X base; offset, pre- and post-index; UNKNOWN data `rtU`, site 6). The register writes are
  `pairTail_run`, the
  store data `pairData_run`; the paired store keeps EL0 by `memSet1_ok_el0` (`PairFrames`).
* `pairLoadProg_reads` / `pairStoreProg_reads` and `pairLoadProg_fx` / `pairStoreProg_fx` (`PFx`:
the kit's writes,
  `gprPairCalls` = `ldstCalls` plus `readP`/`writeP`, `gprPairChoices` = `ldstChoices` plus
  LDPOVERLAP 1197). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem bigEndian_run (s : State) (el0 : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    BigEndian .AccessType_GPR s = .ok (bigEnd s.regs) (bigEndState s) := by
  have u : UsingAArch32 () (bumpState 739 s) = .ok false (bumpState 739 s) :=
    IsaWitness.Std.Exception.usingAArch32_false (bumpState 739 s) nrw (by
      have : featureAt (bumpState 739 s).regs .FEAT_AA64EL0 = true := h64
      simp [this])
  have nv : IsFeatureImplemented .FEAT_NV2 (bumpState 739 s) =
      .ok (featureAt s.regs .FEAT_NV2) (bumpState 739 s) :=
    IsaWitness.Std.Exception.isFeatureImplemented_query .FEAT_NV2 (bumpState 739 s)
  have sc := sctlr1_run (bumpState 739 s) el0 h32 h64
  have hp : (bumpState 739 s).regs.PSTATE.EL = 0#2 := el0
  have hnv2 : (AccessType.AccessType_GPR == AccessType.AccessType_NV2) = false := rfl
  unfold BigEndian HaveNV2Ext
  simp (config := { decide := true }) only [bind, EStateM.bind, ArmFull.occLabel, occLabel_run,
    ArmFull.undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, nv, u, sc, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        readReg,
    PreSail.readReg, hp, EL0, beq_self_eq_true, hnv2, EStateM.get, Register.PSTATE]
  rfl

theorem lse2_run (s : State) : HaveLSE2Ext () s = .ok (featureAt s.regs .FEAT_LSE2) s :=
  IsaWitness.Std.Exception.isFeatureImplemented_query .FEAT_LSE2 s

/-- Monadic bind at a state, as a match on the first computation's result. -/
theorem bind_match {α β : Type} (x : SailM α) (f : α → SailM β) (s : State) :
    (x >>= f) s = match x s with
      | .ok v t => f v t
      | .error e t => .error e t := by
  show EStateM.bind x f s = _
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩ <;> simp only [EStateM.bind, h]

theorem writeX64_pstate (d : BitVec 5) (v : BitVec 64) (r : Regs) : (writeX64 d v r).PSTATE =
    r.PSTATE := by
  unfold writeX64; split <;> rfl

/-- `X[t] = v` (64 bits, `t` may be 31), then `m`. -/
theorem xw64_run (Rt : BitVec 5) (v : BitVec 64) (k : Prog) (m : SailM Unit) (s : State)
    (hk : m { s with regs := writeX64 Rt v s.regs } = k.run { s with regs := writeX64 Rt v s.regs })
        :
    (X_set (Rt.toNat : Int) 64 v >>= fun _ => m) s = (setX Rt v k).run s := by
  simp only [setX, Prog.run_setRegs]
  rw [bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rt.toNat v s Rt.isLt)]
  by_cases h : Rt.toNat = 31
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk

/-- `X[t] = v` (32 bits, zero-extended; `t` may be 31), then `m`. -/
theorem xw32_run (Rt : BitVec 5) (v : BitVec 32) (k : Prog) (m : SailM Unit) (s : State)
    (hk : m { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v 64) s.regs } =
      k.run { s with regs := writeX64 Rt (Sail.BitVec.zeroExtend v 64) s.regs }) :
    (X_set (Rt.toNat : Int) 32 v >>= fun _ => m) s = (setX Rt (Sail.BitVec.zeroExtend v 64) k).run s
        := by
  simp only [setX, Prog.run_setRegs]
  rw [bind_okS (IsaWitness.Std.Regs.x_write32_total_spec Rt.toNat v s Rt.isLt)]
  by_cases h : Rt.toNat = 31
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk
  · simp only [h, ↓reduceIte]; simpa [writeX64, h] using hk

theorem zx64 (v : BitVec 64) : Sail.BitVec.zeroExtend v 64 = v := by simp [Sail.BitVec.zeroExtend]

/-- The register writes of a pair load (UNKNOWN data on `rtU`), then the rest `wbM` (writeback and
  SPE tail). -/
theorem pairTail_run (dsz : Nat) (signed : Bool) (hd : (dsz = 32 ∧ signed = false) ∨ (dsz = 64 ∧
    signed = false) ∨
      (dsz = 32 ∧ signed = true)) (Rt Rt2 : BitVec 5) (rtU : Bool) (wbM : SailM Unit) (K : Prog)
    (d1 d2 : BitVec dsz) (st : State) (hwb : ∀ t : State, t.regs.PSTATE.EL = 0#2 → wbM t = K.run t)
    (hel : st.regs.PSTATE.EL = 0#2) :
    (((if rtU = true then
          (__UNKNOWN_bits dsz >>= fun a => __UNKNOWN_bits dsz >>= fun a_1 =>
            pure ((Sail.BitVec.castWidth a : BitVec dsz), (Sail.BitVec.castWidth a_1 : BitVec dsz)))
        else pure (d1, d2)) >>= fun x =>
      (if signed = true then
          (X_set (Rt.toNat : Int) 64 (sign_extend x.fst 64) >>= fun _ =>
            X_set (Rt2.toNat : Int) 64 (sign_extend x.snd 64))
        else
          (X_set (Rt.toNat : Int) dsz (Sail.BitVec.castWidth x.fst) >>= fun _ =>
            X_set (Rt2.toNat : Int) dsz (Sail.BitVec.castWidth x.snd))) >>= fun _ =>
                wbM) : SailM Unit) st =
      (setPair dsz signed rtU Rt Rt2 d1 d2 K).run st := by
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases rtU <;>
    simp only [setPair, pval, ↓reduceIte, Bool.false_eq_true, pure_bind, bind_assoc,
        Sail.BitVec.castWidth_eq, zx64]
  · refine xw32_run _ _ _ _ _ ?_; refine xw32_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq]
    refine xw32_run _ _ _ _ _ ?_; refine xw32_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)
  · refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, zx64]
    refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)
  · refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate]; exact hel)
  · refine unknown_run _ _ _ _ fun w1 => ?_
    refine unknown_run _ _ _ _ fun w2 => ?_
    try simp only [pure_bind, bind_assoc, Sail.BitVec.castWidth_eq]
    refine xw64_run _ _ _ _ _ ?_; refine xw64_run _ _ _ _ _ ?_
    exact hwb _ (by simp only [writeX64_pstate, bump_regs]; exact hel)

macro "pair_load_tail" hc:term "," hacc:ident "," hn:term "," sg:term "," st:term "," hd:ident ","
    rtU:ident "," post:ident : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, Prog.run_call, Prog.run_test, Call.run, Mem.Call.run,
      pbytes, pbytes2,
    bind_assoc]
  refine (bind_okS (lse2_run _)).trans ?_
  rw [pure_bind]
  by_cases hl : (featureAt ($st).regs .FEAT_LSE2 && !$sg) = true
  · simp only [hl, ↓reduceIte, bind_assoc, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := UserView.execConfig_of_readCfg (UserView.memReadP_readCfg _ _ _ _ $st v s1 hres)
          $hc
      rw [$hacc:ident, bind_okS (bigEndian_run s1 hc1.el0 hc1.aarch64 hc1.noAArch32Above
          hc1.aa64el0), pure_bind]
      simp only [hres, bigEndProg, Prog.run_bump, Prog.run_skip, Prog.run_peek, bigEndState,
          bump_regs,
        skipState_regs]
      exact pairTail_run _ _ $hd _ _ _ _ _ _ _ _
        (fun t ht => by cases $post:ident <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte,
                          Bool.false_eq_true] <;>
          first | exact wbTailSP_run _ $hn _ _ _ t ht | exact wbTailX_run _ $hn _ _ _ t)
        (by simp only [bump_regs, skipState_regs]; exact hc1.el0)
    · rename_i e s1 hres
      try simp only [hres]
  · simp only [hl, ↓reduceIte, bind_assoc, Bool.false_eq_true, bind_map_left]
    rw [bind_match]
    split
    · rename_i v s1 hres
      have hc1 := UserView.execConfig_of_readCfg (UserView.memRead_readCfg _ _ _ $st v s1 hres) $hc
      simp only [hres]
      rw [bind_match]
      split
      · rename_i v2 s2 hres2
        have hc2 := UserView.execConfig_of_readCfg (UserView.memRead_readCfg _ _ _ s1 v2 s2 hres2)
            hc1
        try simp only [hres2, pure_bind]
        exact pairTail_run _ _ $hd _ _ _ _ _ _ _ _
          (fun t ht => by cases $post:ident <;> simp only [Bool.not_true, Bool.not_false,
                            ↓reduceIte, Bool.false_eq_true] <;>
            first | exact wbTailSP_run _ $hn _ _ _ t ht | exact wbTailX_run _ $hn _ _ _ t)
          hc2.el0
      · rename_i e s2 hres2
        try simp only [hres2]
    · rename_i e s1 hres
      try simp only [hres]))

theorem pairLoad_run (dsz : Nat) (signed : Bool) (hd : (dsz = 32 ∧ signed = false) ∨ (dsz = 64 ∧
    signed = false) ∨
      (dsz = 32 ∧ signed = true)) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc :
          Bool)
    (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_post_idx dsz .MemOp_LOAD Rn.toNat false offset post
        rtU signed
      Rt.toNat Rt2.toNat tc wbU wb s =
      (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_post_idx
  simp only [pairLoadProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4456 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4457 (bumpState 4456 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4458 (bumpState 4457 (bumpState 4456 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding
    hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_LOAD false false tc
    (adDraw (bumpState 4458 (bumpState 4457 (bumpState 4456 s))))
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs)
    (bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
      (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig (spCheckState t).regs := by
      rw [hr]; exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    generalize spCheckState t = u at hc ⊢
    pair_load_tail hc, hacc, hn, signed, u, hd, rtU, post
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]; exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    pair_load_tail hc, hacc, hn, signed, t, hd, rtU, post

end

/-- The two store data reads (`X[t]` or UNKNOWN each), then `R`. -/
theorem pairData_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rt Rt2 : BitVec 5) (u1 u2 : Bool)
    (R : BitVec dsz → BitVec dsz → SailM Unit) (K : BitVec dsz → BitVec dsz → Prog) (st : State)
    (hK : ∀ d1 d2 (t : State), t.regs = st.regs → R d1 d2 t = (K d1 d2).run t) :
    (((if u1 = true then (Sail.BitVec.castWidth <$> __UNKNOWN_bits dsz : SailM (BitVec dsz))
        else Sail.BitVec.castWidth <$> X_read (Rt.toNat : Int) dsz) >>= fun x =>
      (if u2 = true then (Sail.BitVec.castWidth <$> __UNKNOWN_bits dsz : SailM (BitVec dsz))
        else Sail.BitVec.castWidth <$> X_read (Rt2.toNat : Int) dsz) >>= fun x_1 =>
               R x x_1) : SailM Unit) st =
      (storeDataProg dsz Rt u1 fun d1 => storeDataProg dsz Rt2 u2 fun d2 => K d1 d2).run st := by
  rcases hd with rfl | rfl <;> cases u1 <;> cases u2 <;>
    simp (config := { decide := true }) only [storeDataProg, ↓reduceIte, Bool.false_eq_true,
        bind_map_left,
      Prog.run_peek, storeData, reduceCtorEq]
  all_goals first
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ Rt.isLt)).trans ?_)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ Rt.isLt)).trans ?_)
    | (refine unknown_run _ _ _ _ (fun w1 => ?_))
  all_goals first
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read32_total_spec _ _ Rt2.isLt)).trans ?_)
    | (refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ _ Rt2.isLt)).trans ?_)
    | (refine unknown_run _ _ _ _ (fun w2 => ?_))
  all_goals (try simp only [Prog.run_peek])
  all_goals (try simp (config := { decide := true }) only [storeData, Sail.BitVec.castWidth_eq,
                   ↓reduceIte,
    reduceCtorEq])
  all_goals exact hK _ _ _ (by first | rfl | simp only [bump_regs])

/-- A model action followed by `f`, against a program call whose run is (definitionally) that
  action. -/
theorem call_bind {α : Type} (c : State → Call α) (k : α → Prog) (x : SailM α) (f : α → SailM Unit)
    (s : State)
    (hx : (c s).run = x) (hk : ∀ v t, x s = .ok v t → f v t = (k v).run t) :
    (x >>= f) s = (Prog.call c k).run s := by
  rw [Prog.run_call, hx, bind_match]
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩
  · exact hk v t h
  · rfl

/-- After the store data: the paired (FEAT_LSE2) or two single stores, the writeback and the SPE
  tail. -/
macro "pair_store_mem" hc:term "," hacc:ident "," hn:term "," st:term "," post:ident : tactic =>
    `(tactic| (
  simp only [Prog.run_test, pbytes, pbytes2, bind_assoc]
  refine (bind_okS (lse2_run _)).trans ?_
  by_cases hl : featureAt ($st).regs .FEAT_LSE2 = true
  · simp only [hl, ↓reduceIte, bind_assoc, bind_map_left, Prog.run_bump]
    obtain ⟨v0, hv0⟩ : ∃ v0, undefined_bitvector_at (nextLabel 4459 $st) (Sail.Int.toNatChecked (2 *
        (_ : Int)))
        (bumpState 4459 $st) = .ok v0 (bumpState 4459 $st) := ⟨_, rfl⟩
    rw [bind_okS (occLabel_run 4459 $st), bind_okS hv0]
    have hcb : ReadyBtiStep.ExecutionConfig (bumpState 4459 $st).regs := by
        simp only [bump_regs]; exact $hc
    rw [$hacc:ident, bind_okS (bigEndian_run _ hcb.el0 hcb.aarch64 hcb.noAArch32Above hcb.aa64el0)]
    simp only [bigEndProg, Prog.run_bump, Prog.run_skip, Prog.run_peek, bigEndState, bump_regs,
        skipState_regs,
      pairFull]
    have hel : (bumpState 667 (skipState (regime0Sites ($st).regs) (bumpState 739 (bumpState 4459
        $st)))).regs.PSTATE.EL
        = 0#2 := by simp only [bump_regs, skipState_regs]; exact ($hc).el0
    refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
    have hel1 := memSet1_ok_el0 _ _ _ _ _ _ _ hres hel
    cases $post:ident <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        <;>
      first | exact wbTailSP_run _ $hn _ _ _ _ hel1 | exact wbTailX_run _ $hn _ _ _ _
  · simp only [hl, ↓reduceIte, bind_assoc, Bool.false_eq_true]
    refine call_bind _ _ _ _ _ rfl (fun v1 s1 hres => ?_)
    have hel1 := memSet_ok_el0 _ _ _ _ _ _ hres ($hc).el0
    refine call_bind _ _ _ _ _ rfl (fun v2 s2 hres2 => ?_)
    have hel2 := memSet_ok_el0 _ _ _ _ _ _ hres2 hel1
    cases $post:ident <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        <;>
      first | exact wbTailSP_run _ $hn _ _ _ _ hel2 | exact wbTailX_run _ $hn _ _ _ _))

theorem pairStore_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5) (offset : BitVec
    64)
    (post wb wbU rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_post_idx dsz .MemOp_STORE Rn.toNat false offset post
        rtU false
      Rt.toNat Rt2.toNat tc wbU wb s =
      (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_post_idx
  simp only [pairStoreProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4456 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4457 (bumpState 4456 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4458 (bumpState 4457 (bumpState 4456 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE false (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding
    hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_STORE false false tc
    (adDraw (bumpState 4458 (bumpState 4457 (bumpState 4456 s))))
    (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4458 (bumpState 4457 (bumpState 4456 s))).regs)
    (bumpState 769 (bumpState 4458 (bumpState 4457 (bumpState 4456 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · have hpf : (MemOp.MemOp_STORE != MemOp.MemOp_PREFETCH) = true := by decide
    simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
      (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig (spCheckState t).regs := by
      rw [hr]; exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    have hcu : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact hc
    pair_store_mem hcu, hacc, hn, u, post
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]; exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    have hcu : ReadyBtiStep.ExecutionConfig u.regs := by rw [hu]; exact hc
    pair_store_mem hcu, hacc, hn, u, post

/-! ## Reads -/

theorem bigEndProg_reads {k : Bool → Prog} (hk : ∀ b, (k b).Reads ldstReads) : (bigEndProg k).Reads
    ldstReads :=
  .bump <| .skip (fun _ _ h => by rw [regime0Sites_agree (sysEq_of_agree h)]) <| .bump <|
    .peek (fun _ _ h => by unfold bigEnd; rw [sctlr0_agree (sysEq_of_agree h)]) hk

theorem setPair_reads (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz) {k :
    Prog}
    (hk : k.Reads ldstReads) : (setPair dsz signed rtU Rt Rt2 d1 d2 k).Reads ldstReads := by
  unfold setPair
  split
  · exact .choose fun _ => .choose fun _ => setX_reads _ _ (setX_reads _ _ hk)
  · exact setX_reads _ _ (setX_reads _ _ hk)

theorem pairLoadProg_reads (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) : (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU
        tc).Reads ldstReads :=
  .bump <| .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    .test (fun _ _ h => by simp only [featureAt_congr (sysEq_of_agree h).feat])
      (.call (fun _ _ _ => rfl) fun _ =>
          bigEndProg_reads fun _ => setPair_reads _ _ _ _ _ _ _ (wbTail_reads _ _ _ _))
      (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ =>
        setPair_reads _ _ _ _ _ _ _ (wbTail_reads _ _ _ _))

theorem pairStoreProg_reads (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU
    tc : Bool) :
    (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc).Reads ldstReads :=
  .bump <| .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    storeDataProg_reads dsz Rt _ fun _ => storeDataProg_reads dsz Rt2 _ fun _ =>
    .test (fun _ _ h => by simp only [featureAt_congr (sysEq_of_agree h).feat])
      (.bump <| bigEndProg_reads fun _ => .call (fun _ _ _ => rfl) fun _ => wbTail_reads _ _ _ _)
      (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => wbTail_reads _ _ _ _)

theorem choiceSites_mono {ks ks' : List Nat} (hk : ∀ k ∈ ks, k ∈ ks') {p : Prog} (h : p.ChoiceSites
    ks) :
    p.ChoiceSites ks' := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose hs _ ih => exact .choose (hk _ hs) ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem ldstCalls_sub : ∀ k ∈ ldstCalls, k ∈ gprPairCalls := by
  intro k hk
  simp only [ldstCalls, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [gprPairCalls]

theorem ldstChoices_sub : ∀ k ∈ ldstChoices, k ∈ gprPairChoices := by
  intro k hk
  simp only [ldstChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [gprPairChoices]

theorem Fx.toP {p : Prog} (h : Fx p) : PFx p :=
  ⟨h.w, calls_mono ldstCalls_sub h.c, choiceSites_mono ldstChoices_sub h.k⟩

theorem pbump {site : Nat} {k : Prog} (h : PFx k) : PFx (.bump site k) := ⟨.bump h.w, .bump h.c,
    .bump h.k⟩

theorem pchoose6 {α : Type} {u : Undef α} {k : α → Prog} (h : ∀ v, PFx (k v)) : PFx (.choose 6 u k)
    :=
  ⟨.choose fun _ => (h _).w, .choose fun _ => (h _).c, .choose (by simp [gprPairChoices]) fun _ =>
      (h _).k⟩

theorem ptest {c : State → Bool} {t e : Prog} (ht : PFx t) (he : PFx e) : PFx (.test c t e) :=
  ⟨.test ht.w he.w, .test ht.c he.c, .test ht.k he.k⟩

theorem pcall {α : Type} {c : State → Call α} {k : α → Prog} (hc : ∀ s, (c s).kind ∈ gprPairCalls)
    (h : ∀ v, PFx (k v)) : PFx (.call c k) :=
  ⟨.call fun _ => (h _).w, .call hc fun _ => (h _).c, .call fun _ => (h _).k⟩

theorem paccGPR (memop : MemOp) (nt priv tc : Bool) {k : AccessDescriptor → Prog} (hk : ∀ D, PFx (k
    D)) :
    PFx (accGPRProg memop nt priv tc k) :=
  ⟨.choose fun _ => .skip (.peek fun _ => (hk _).w), .choose fun _ =>
      .skip (.peek fun _ => (hk _).c),
    .choose (by simp [gprPairChoices]) fun _ => .skip (.peek fun _ => (hk _).k)⟩

theorem pbase (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, PFx (k v)) : PFx (baseProg Rn k) :=
    by
  unfold baseProg spCheckProg
  split
  · exact ⟨.bump <| .skip <| .test (.call fun _ => .peek fun _ => (hk _).w) (.peek fun _ =>
      (hk _).w),
      .bump <| .skip <| .test (.call (fun _ => by simp [Call.kind, Exc.kind, gprPairCalls]) fun _ =>
        .peek fun _ => (hk _).c) (.peek fun _ => (hk _).c),
      .bump <| .skip <| .test (.call fun _ => .peek fun _ => (hk _).k) (.peek fun _ => (hk _).k)⟩
  · exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem pbigEnd {k : Bool → Prog} (hk : ∀ b, PFx (k b)) : PFx (bigEndProg k) :=
  ⟨.bump <| .skip <| .bump <| .peek fun _ => (hk _).w, .bump <| .skip <| .bump <| .peek fun _ =>
      (hk _).c,
    .bump <| .skip <| .bump <| .peek fun _ => (hk _).k⟩

theorem psetPair (dsz : Nat) (signed rtU : Bool) (Rt Rt2 : BitVec 5) (d1 d2 : BitVec dsz) {k : Prog}
    (hk : Fx k) :
    PFx (setPair dsz signed rtU Rt Rt2 d1 d2 k) := by
  unfold setPair
  split
  · exact pchoose6 fun _ => pchoose6 fun _ => Fx.toP (setX_fx _ _ (setX_fx _ _ hk))
  · exact Fx.toP (setX_fx _ _ (setX_fx _ _ hk))

theorem pstoreData (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) {k : BitVec dsz → Prog} (hk : ∀ d, PFx
    (k d)) :
    PFx (storeDataProg dsz Rt rtU k) := by
  unfold storeDataProg
  split
  · exact pchoose6 fun _ => hk _
  · exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem pairLoadProg_fx (dsz : Nat) (signed : Bool) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64)
    (post wb wbU rtU tc : Bool) : PFx (pairLoadProg dsz signed Rn Rt Rt2 offset post wb wbU rtU tc)
        :=
  pbump <| pbump <| pbump <| paccGPR _ _ _ _ fun _ => pbase Rn fun _ =>
    ptest (pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pbigEnd fun _ =>
        psetPair _ _ _ _ _ _ _ (wbTail_fx _ _ _ _))
      (pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
          psetPair _ _ _ _ _ _ _ (wbTail_fx _ _ _ _))

theorem pairStoreProg_fx (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc
    : Bool) :
    PFx (pairStoreProg dsz Rn Rt Rt2 offset post wb wbU rtU tc) :=
  pbump <| pbump <| pbump <| paccGPR _ _ _ _ fun _ => pbase Rn fun _ =>
    pstoreData dsz Rt _ fun _ => pstoreData dsz Rt2 _ fun _ =>
    ptest (pbump <| pbigEnd fun _ =>
        pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        Fx.toP (wbTail_fx _ _ _ _))
      (pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
            Fx.toP (wbTail_fx _ _ _ _))


end IsaWitness.Std.LdstKit
