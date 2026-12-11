/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairAlignedCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.MemSet2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3 write side: the half-aligned pair crossing a 16-byte quantity

A GPR pair store (`Mem_set__2 … true false`, 8 or 16 bytes, half-aligned) that crosses a 16-byte quantity runs as
two half stores. The existing chain (`PairTerminal`) hands its abort continuation only the abort state's
registers, and reports only registers on success. Here the same two-half combinator is used with a general final
post (`set2_alignedPairCross_post`: a copy of the private `PairTerminal.set2_alignedPairCross_with_terminal`
with its last post generalized, kept local because changing that file in place rebuilds 106 GB10 chip modules), and each half
runs through `storeHalf_mem`: the abort continuation is `readAbort_entry` at the half's start state, which carries
`ExecInvW W sX` (`Stable`), and a completed half keeps it (`execInvW_storePost`).

Tags: each completed half must keep tags (the abort after the first half is measured from `sX`). Each half's
`StorePost` carries it (S1 amendment, signed by Doug 2026-12-10: `StorePost` carries `s'.tags = s.tags`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem set2_alignedPairCross_post {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (v : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop)
    (first : ∀ (value : BitVec (readHalf n * 8)) t, Frame s t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va (readHalf n) acc true false value) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (Post : State → Prop)
    (second : ∀ (value : BitVec (readHalf n * 8)) t, t.regs = s.regs → Stable t →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 (BitVec.addInt va (readHalf n)) (readHalf n) acc true false value) t
        (fun _ t => Post t)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc true false v) s (fun _ t => Post t) := by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, modelAligned, Bool.not_true, ite_true, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have checked := frame.trans draw
  rw [store.be]
  have endian := LdstKit.bigEndian_run u
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd u.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState u, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) u (fun big t => big = false ∧ t = LdstKit.bigEndState u)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.bigEndState u
  have total := checked.trans (frame_bigEndState u)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl <;> rfl
  have quantityFalse : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok false atStore := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, atStore, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      atStore (fun quantity state => quantity = false ∧ state = atStore))) fun _ state tested => ?_
  obtain ⟨rfl, rfl⟩ := tested
  simp only [Bool.false_eq_true, ite_false, Bool.and_false, Bool.true_and, ite_true]
  have halfPositive : (readHalf n >b 0) = true := by rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) halfPositive rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1650) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1651) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have fullWidth : (((n : Int) *i 8) == (((readHalf n : Int) *i 8) +i ((readHalf n : Int) *i 8))) = true := by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) fullWidth rfl)) fun _ state same => ?_
  subst state
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.ofOk (P := fun b t => b = featureAt ready.regs .FEAT_LRCPC3 ∧ t = ready) lrcpc ⟨rfl, rfl⟩))
    fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have halfWidth : (readHalf n == 1 || readHalf n == 2 || readHalf n == 4 || readHalf n == 8 || readHalf n == 16) = true := by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) halfWidth rfl)) fun _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (first _ ready readyFrame) fun _ middle firstPost => ?_
  exact second _ middle firstPost.1 firstPost.2

/-- A half store at a call state `t` of the instruction started at `sX`: completes with its `StorePost`, or takes
the data abort into `ReadAbortDone W sX`. -/
private theorem storeHalf_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX t : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX t) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} (scope : InScope t va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (memory : MemPremises t)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ram : ∀ alt ∈ (translate c (memOf t) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (AArch64_MemSingle_set__1 va n acc true false value) t
      (fun _ t' => StorePost t (translate c (memOf t) (accessOf acc true) va) c.ee n
        (Sail.BitVec.castWidth value) t') := by
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf t) (accessOf acc true) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf t) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨v, t', actual, post⟩ := storeSingle_run true value scope store memory.lse2 memory.noMTE2
      width quantity chunks
    exact Or.inl ⟨v, t', actual, by simpa only [castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) t va n acc true false
      value width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope (.inl gpr) true faults
        (Cycle.Proof.readAbort_entry hW ha64 h true scope notIfetch)))

/-- **The half-aligned crossing pair, as `NormalOrTakenWith`.** -/
private theorem memSet2PairCross_mem {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope u va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (firstRam : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) :
    NormalOrTakenWith (Cycle.Proof.ReadAbortDone W sX) (Mem_set__2 va n acc true false v) u
      (fun _ t => Cycle.Proof.ExecInvW W sX t) := by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = u.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det u scope.execEL0) regs).trans memory.noAlignCheck⟩
  have notFetch : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  have isWrite : (accessOf acc true).write = true := store.write
  exact set2_alignedPairCross_post scope store memory gpr v width aligned crosses little
    (fun t => Cycle.Proof.ExecInvW W sX t ∧
      ∃ low, StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t)
    (by
      intro low t frame
      have here := inScope_same_regs_mem scope frame.1 frame.2.1
      have sameMem : memOf t = memOf u := by unfold memOf; rw [frame.2.1]
      have hT : Cycle.Proof.ExecInvW W sX t :=
        Cycle.Proof.execInvW_same frame.1 frame.2.1 frame.2.2.2.2.2.2 h
      rcases storeHalf_mem hW ha64 hT here store gpr low (premises frame.1) halfWidth firstQuantity
        (by rw [sameMem]; exact firstRam) with ⟨⟨⟩, after, completed, post⟩ | fault
      · have hAfter : Cycle.Proof.ExecInvW W sX after :=
          Cycle.Proof.execInvW_storePost hB hT here.cfg notFetch isWrite
            (Cycle.Proof.storePage_of_quantity halfWidth firstQuantity) post
            (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post; exact ht)
        have same : after.regs = t.regs := by
          obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
          exact regs
        rw [sameMem] at post
        exact Or.inl ⟨(), after, completed, same.trans frame.1, hAfter, _, StorePost.before frame post⟩
      · exact Or.inr fault)
    (fun t => Cycle.Proof.ExecInvW W sX t)
    (by
      intro high t regs ⟨hT, low, post⟩
      obtain ⟨here, ram⟩ := secondRam low t post
      rcases storeHalf_mem hW ha64 hT here store gpr high (premises regs) halfWidth secondQuantity ram with
        ⟨⟨⟩, after, completed, post2⟩ | fault
      · exact Or.inl ⟨(), after, completed,
          Cycle.Proof.execInvW_storePost hB hT here.cfg notFetch isWrite
            (Cycle.Proof.storePage_of_quantity halfWidth secondQuantity) post2
              (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ht⟩ := post2; exact ht)⟩
      · exact Or.inr fault)

end IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The half-aligned crossing pair store call obligation.** At a call state `u` (`ExecInvW W sX u`), a GPR pair
store (`Mem_set__2 … true false`, 8 or 16 bytes) aligned to its half and crossing a 16-byte quantity either
completes keeping `ExecInvW W sX` or takes a data abort into `ReadAbortDone W sX`. Each half store keeps
tags by its `StorePost`. -/
theorem memSet2PairCross_runOK2 {W : Footprint} (hW : WriteFpOK W) {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hB : DataMemoryBacked sX) (h : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg} (scope : Translate.InScope u va acc c) (store : Mem.Store.StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : Mem.Store.MemPremises u) (width : n = 8 ∨ n = 16)
    (aligned : Mem.Store.isAligned va (n / 2) = true) (crosses : ¬ Mem.Store.inQuantity16 va n)
    (little : Translate.runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (firstRam : ∀ alt ∈ (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      Mem.Store.StorePost u (Translate.translate c (Translate.memOf u) (Translate.accessOf acc true) va) c.ee
        (readHalf n) low t →
      Translate.InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
          (BitVec.addInt va (readHalf n))).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, Translate.isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56) :
    RunOK2 (ExecInvW W sX) (ExecW sX) (ReadAbortDone W sX) (Mem_set__2 va n acc true false v u) := by
  rcases Translate.Proof.memSet2PairCross_mem hW ha64 hB h scope store gpr memory width aligned crosses little v
    firstRam secondRam with ⟨⟨⟩, final, completed, hfin⟩ | ⟨tE, taken, hdone⟩
  · rw [completed]
    exact (runOK2_ok _ _).2 hfin
  · rw [taken]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; decide,
      by rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]; exact hdone⟩

end


end IsaWitness.Std.Cycle.Proof
