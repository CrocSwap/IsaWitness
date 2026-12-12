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

import all IsaWitness.Std.Arch.Memory.Internal.StorePair

/-! Refine the S3 aligned pair decomposition at the first store. The
first continuation receives the exact bytes of the low half so that
a subsequent abort can be related to the original store value. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

set_option maxHeartbeats 2000000
private theorem pair_low_post {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (v : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : State → Prop)
    (first : ∀ (value : BitVec (readHalf n * 8)) t, Frame s t →
      (∀ j < readHalf n, value.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) →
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
  refine normalOrTakenWith_bind (first _ ready readyFrame ?_) fun _ middle firstPost => ?_
  case refine_2 => exact second _ middle firstPost.1 firstPost.2
  · intro j hj
    rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract]
    · congr 1
      simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
    all_goals simp (disch := omega) only [readHalf, Int.toNatChecked_of_nonneg, ediv2] at hj ⊢ <;> omega

end IsaWitness.Std.Translate.Proof
