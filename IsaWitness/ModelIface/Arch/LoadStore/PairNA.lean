/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.LoadStore.PairNA.Defs
import IsaWitness.ModelIface.Arch.LoadStore.PairNA.Defs
public import IsaWitness.ModelIface.Arch.LoadStore.PairDecode

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: non-temporal pairs (LDNP, STNP)

`execute_aarch64_instrs_memory_pair_general_no_alloc` (draws 4447-4449, a non-temporal access
descriptor): the load
reads one paired access with FEAT_LSE2, otherwise two; the store always writes two. The decodes fix
`wback` and
`postindex` false, so the tail is the SPE sample alone.

* `pairLoadNA_run` / `pairStoreNA_run`: the execute as `pairLoadNAProg` / `pairStoreNAProg`.
* `pairDecodeNA_run`: the decode (LDPOVERLAP 1197, the datasize assertion, end of decode) as
`ldpOverlap`.
* Reads under `ldstReads`; effects as `PFx`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit
noncomputable section

theorem na_hd {dsz : Nat} (hd : dsz = 32 ∨ dsz = 64) :
    (dsz = 32 ∧ false = false) ∨ (dsz = 64 ∧ false = false) ∨ (dsz = 32 ∧ false = true) := by
  rcases hd with h | h
  · exact .inl ⟨h, rfl⟩
  · exact .inr (.inl ⟨h, rfl⟩)

/-- The register writes of a non-temporal pair load (UNKNOWN data on `rtU`), then the SPE tail. -/
theorem pairTailNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rt Rt2 : BitVec 5) (rtU : Bool)
    (d1 d2 : BitVec dsz) (st : State) (hel : st.regs.PSTATE.EL = 0#2) :
    (((if rtU = true then
          (__UNKNOWN_bits dsz >>= fun a => __UNKNOWN_bits dsz >>= fun a_1 =>
            pure ((Sail.BitVec.castWidth a : BitVec dsz), (Sail.BitVec.castWidth a_1 : BitVec dsz)))
        else pure (d1, d2)) >>= fun x =>
      X_set (Rt.toNat : Int) dsz (Sail.BitVec.castWidth x.fst) >>= fun _ =>
        X_set (Rt2.toNat : Int) dsz (Sail.BitVec.castWidth x.snd) >>= fun _ =>
          readReg Register.SPESampleInFlight >>= fun w =>
            if w = true then SPESampleGeneralPurposeLoadStore () else pure ()) : SailM Unit) st =
      (setPair dsz false rtU Rt Rt2 d1 d2 speTail).run st := by
  rw [← pairTail_run dsz false (na_hd hd) Rt Rt2 rtU _ speTail d1 d2 st (fun t _ => speTail_run t)
      hel]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]

macro "pairna_load_tail" hc:term "," hacc:ident "," st:term "," hd:ident : tactic => `(tactic| (
  simp only [Bool.not_false, Bool.not_true, Prog.run_call, Prog.run_test, Call.run, Mem.Call.run,
      pbytes, pbytes2,
    bind_assoc, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine (bind_okS (lse2_run _)).trans ?_
  by_cases hl : featureAt ($st).regs .FEAT_LSE2 = true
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
      exact pairTailNA_run _ $hd _ _ _ _ _ _ (by
          simp only [bump_regs, skipState_regs]; exact hc1.el0)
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
        exact pairTailNA_run _ $hd _ _ _ _ _ _ hc2.el0
      · rename_i e s2 hres2
        try simp only [hres2]
    · rename_i e s1 hres
      try simp only [hres]))

theorem pairLoadNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5) (offset :
    BitVec 64)
    (rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_no_alloc dsz .MemOp_LOAD Rn.toNat true offset false
        rtU
      Rt.toNat Rt2.toNat tc false s =
      (pairLoadNAProg dsz Rn Rt Rt2 offset rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_no_alloc
  simp only [pairLoadNAProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4447 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4448 (bumpState 4447 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4449 (bumpState 4448 (bumpState 4447 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_LOAD true (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding
    hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_LOAD true false tc
    (adDraw (bumpState 4449 (bumpState 4448 (bumpState 4447 s))))
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs = acc
  have hacc : acc.acctype = .AccessType_GPR := by rw [← hacc0]; rfl
  generalize ht : skipState (accSites (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs)
    (bumpState 769 (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))) = t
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
    pairna_load_tail hc, hacc, u, hd
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    have hc : ReadyBtiStep.ExecutionConfig t.regs := by
      rw [hrt]; exact ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
    try simp only [rd64, hn, ↓reduceIte]
    pairna_load_tail hc, hacc, t, hd

theorem pairStoreNA_run (dsz : Nat) (hd : dsz = 32 ∨ dsz = 64) (Rn Rt Rt2 : BitVec 5) (offset :
    BitVec 64)
    (rtU tc : Bool) (s : State) (hm : MemReady s) :
    execute_aarch64_instrs_memory_pair_general_no_alloc dsz .MemOp_STORE Rn.toNat true offset false
        rtU
      Rt.toNat Rt2.toNat tc false s =
      (pairStoreNAProg dsz Rn Rt Rt2 offset rtU tc).run s := by
  unfold execute_aarch64_instrs_memory_pair_general_no_alloc
  simp only [pairStoreNAProg, Prog.run_bump, accGPRProg_run]
  refine (bind_dead _ _ s (bumpState 4447 s) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4448 (bumpState 4447 s)) default ?_ ?_).trans ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  refine (bind_dead _ _ _ (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) default ?_ ?_).trans
      ?_
  · exact ⟨_, rfl⟩
  · intro _ _; rfl
  have hp : (s.regs.PSTATE.EL != EL0) = false := by simp [hm.el0, EL0]
  refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE)
    (s' := bumpState 4449 (bumpState 4448 (bumpState 4447 s))) rfl).trans ?_
  refine (bind_okS (createAccDescGPR_run .MemOp_STORE true (s.regs.PSTATE.EL != EL0) tc
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))) hm.el0 hm.noAArch32Above hm.aa64el0
        hm.securityEncoding
    hm.nRW)).trans ?_
  rw [hp]
  generalize hacc0 : accGPR0 MemOp.MemOp_STORE true false tc
    (adDraw (bumpState 4449 (bumpState 4448 (bumpState 4447 s))))
    (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs = acc
  generalize ht : skipState (accSites (bumpState 4449 (bumpState 4448 (bumpState 4447 s))).regs)
    (bumpState 769 (bumpState 4449 (bumpState 4448 (bumpState 4447 s)))) = t
  have hrt : t.regs = s.regs := by rw [← ht, skipState_regs]; rfl
  by_cases hn : Rn.toNat = 31
  · simp only [hn, beq_self_eq_true, ↓reduceIte, baseProg, bind_assoc]
    refine spCheckProg_run _ _ t (by rw [hrt]; exact hm.el0) (by rw [hrt]; exact hm.noAArch32Above)
      (by rw [hrt]; exact hm.aa64el0) ?_
    have hr : (spCheckState t).regs = s.regs := by
        simp [spCheckState, skipState_regs, bump_regs, hrt]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.sp_read_el0 _ (by rw [hr]; exact hm.el0))).trans ?_
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    pairna_store_mem
  · have hb : (Rn.toNat == 31) = false := by simp [hn]
    simp only [hb, ↓reduceIte, baseProg, hn, Bool.false_eq_true, bind_assoc]
    rw [Prog.run_peek]
    refine (bind_okS (IsaWitness.Std.Regs.x_read64_total_spec Rn.toNat t Rn.isLt)).trans ?_
    try simp only [rd64, hn, ↓reduceIte]
    refine pairData_run _ hd _ _ _ _ _ _ _ (fun d1 d2 u hu => ?_)
    pairna_store_mem

theorem pairDecodeNA_run (b ovLDP : Bool) (msg3 msg4 : String) (dsOk : Bool) (hds : dsOk = true)
    (m : Bool → SailM Unit) (k : Bool → Prog) (t : State) (hb : featureAt t.regs .FEAT_BTI = b)
    (nrw : t.regs.PSTATE.nRW = 0#1) (aa64 : featureAt t.regs .FEAT_AA64EL0 = true)
    (hmk : ∀ rtU (u : State), u.regs = t.regs → m rtU u = (k rtU).run u) :
    pairDecodeNA ovLDP msg3 msg4 dsOk m t = (ldpOverlap b ovLDP k).run t :=
  ldpBlock_run b ovLDP msg3 msg4 dsOk hds m k t hb nrw aa64 hmk

/-! ## Reads and effects -/

theorem pairLoadNAProg_reads (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool)
    :
    (pairLoadNAProg dsz Rn Rt Rt2 offset rtU tc).Reads ldstReads :=
  .bump <| .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    .test (fun _ _ h => by simp only [featureAt_congr (sysEq_of_agree h).feat])
      (.call (fun _ _ _ => rfl) fun _ =>
          bigEndProg_reads fun _ => setPair_reads _ _ _ _ _ _ _ speTail_reads)
      (.call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ =>
        setPair_reads _ _ _ _ _ _ _ speTail_reads)

theorem pairStoreNAProg_reads (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc :
    Bool) :
    (pairStoreNAProg dsz Rn Rt Rt2 offset rtU tc).Reads ldstReads :=
  .bump <| .bump <| .bump <| accGPRProg_reads _ _ _ fun _ => baseProg_reads Rn fun _ =>
    storeDataProg_reads dsz Rt _ fun _ => storeDataProg_reads dsz Rt2 _ fun _ =>
      .call (fun _ _ _ => rfl) fun _ => .call (fun _ _ _ => rfl) fun _ => speTail_reads

theorem pairLoadNAProg_fx (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) :
    PFx (pairLoadNAProg dsz Rn Rt Rt2 offset rtU tc) :=
  pbump <| pbump <| pbump <| paccGPR _ _ _ _ fun _ => pbase Rn fun _ =>
    ptest (pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pbigEnd fun _ =>
        psetPair _ _ _ _ _ _ _ speTail_fx)
      (pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
          psetPair _ _ _ _ _ _ _ speTail_fx)

theorem pairStoreNAProg_fx (dsz : Nat) (Rn Rt Rt2 : BitVec 5) (offset : BitVec 64) (rtU tc : Bool) :
    PFx (pairStoreNAProg dsz Rn Rt Rt2 offset rtU tc) :=
  pbump <| pbump <| pbump <| paccGPR _ _ _ _ fun _ => pbase Rn fun _ =>
    pstoreData dsz Rt _ fun _ => pstoreData dsz Rt2 _ fun _ =>
      pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ =>
        pcall (fun _ => by simp [Call.kind, Mem.Call.kind, gprPairCalls]) fun _ => Fx.toP speTail_fx

end
end IsaWitness.Std.LdstKit
