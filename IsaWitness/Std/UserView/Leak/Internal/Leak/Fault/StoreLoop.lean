/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
import IsaWitness.Std.Model.Run
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem memSet2_byteCross_indexed {terminal : State → Prop} {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (dataEndian : BigEndian acc.acctype = BigEndian .AccessType_GPR)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (v : BitVec (n * 8))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (unaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : Nat → State → Prop) (initial : Stable 0 s)
    (stableFrame : ∀ a b i, Frame a b → Stable i a → Stable i b)
    (stableBump : ∀ (k : Nat) a i, Stable i a → Stable i (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (value : BitVec 8) (t : State), t.regs = s.regs →
      Stable i t → value.extractLsb' 0 8 = v.extractLsb' (8 * i) 8 →
      NormalOrTakenWith terminal (AArch64_MemSingle_set (va + BitVec.ofNat 64 i) 1 acc aligned value) t
        (fun _ u => u.regs = s.regs ∧ Stable (i+1) u)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc pair false v) s (fun _ t => t.regs = s.regs ∧ Stable (1+(n-1)) t) := by
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [dataEndian] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, unaligned, Bool.not_false, ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u init))
    fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  rw [dataEndian]
  have endian := LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.bigEndState before, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) before (fun big t => big = false ∧ t = LdstKit.bigEndState before)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl <;> rfl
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
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  have sizeOk : ArmFull.assert (n >b 1) "sail-inputs/03-v8_base.sail:28314.23-28314.24" atStore =
      .ok () atStore := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = atStore) sizeOk rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1648) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1649) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) ready = .ok false ready := by
    rw [bind_okS lrcpc]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, ready, highFirst, rfl, rfl⟩ : Runs
      (do let _ ← HaveLRCPC3Ext (); pure false) ready
      (fun high state => high = false ∧ state = ready))) fun _ state determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst state
  simp only [Bool.false_eq_true, ite_false]
  have first := lane 0 (by omega) false (Sail.BitVec.extractLsb v 7 0) ready readyFrame.1
    (stableFrame _ _ 0 readyFrame initial) (byte_extract v 7 0 0 (by decide))
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun _ u memoryPost => ?_
  obtain ⟨regs, stable⟩ := memoryPost
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) ∧
          t = bumpState 1195 u))) fun _ after determined => ?_
  obtain ⟨rfl, same⟩ := determined
  subst after
  have allowed : ArmFull.assert
      (((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) == Constraint.Constraint_FAULT) ||
        ((if Sail.Int.toNatChecked draw == 0 then Constraint.Constraint_FAULT else Constraint.Constraint_NONE) == Constraint.Constraint_NONE))
      "sail-inputs/03-v8_base.sail:28329.63-28329.64" (bumpState 1195 u) = .ok () (bumpState 1195 u) := by
    split <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.ofOk (P := fun _ t => t = bumpState 1195 u) allowed rfl)) fun _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun i (_ : Unit) t => t.regs = s.regs ∧ Stable i t)
      ?_ () (bumpState 1195 u) ⟨regs, stableBump 1195 u 1 stable⟩ ?_) fun _ final after => ?_
  · intro i lower upper _ state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind (lane i (by omega) _ _ state post.1 post.2
      ((byte_eq v i).trans (extractLsb'_castWidth (Nat.mul_comm _ _) v _))) fun _ endState effect => ?_
    exact Or.inl ⟨_, _, rfl, (), rfl, effect⟩
  · simp [RangeFold.boundsFrom]
    omega
  · exact Or.inl ⟨(), final, rfl, after⟩

end IsaWitness.Std.Translate.Proof
