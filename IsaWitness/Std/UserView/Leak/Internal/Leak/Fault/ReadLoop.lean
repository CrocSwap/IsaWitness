/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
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

private theorem memRead2_byteCross_indexed {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : IsaWitness.Std.Translate.InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
      (fun b u => b = false ∧ Frame t u))
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (Stable : Nat → State → Prop) (initial : Stable 0 s)
    (stableFrame : ∀ a b i, Frame a b → Stable i a → Stable i b)
    (stableBump : ∀ (k : Nat) a i, Stable i a → Stable i (bumpState k a))
    (lane : ∀ i < n, ∀ (aligned : Bool) (t : State), t.regs = s.regs → Stable i t →
      NormalOrTakenWith terminal (AArch64_MemSingle_read (va + BitVec.ofNat 64 i) 1 acc aligned) t
        (fun _ u => u.regs = s.regs ∧ Stable (i+1) u)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc pair false) s
      (fun _ t => t.regs = s.regs ∧ Stable (1+(n-1)) t) := by
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, misaligned, Bool.not_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame))) fun seed u next => ?_
  have prefixFrame := frame.trans next
  simp only [ite_true]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (guard u prefixFrame)) fun guard cut hguard => ?_
  obtain ⟨rfl, afterGuard⟩ := hguard
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have beforeQuantity := prefixFrame.trans afterGuard
  have lseOn : HaveLSE2Ext () cut = .ok true cut := by
    rw [HaveLSE2Ext, feature_run, beforeQuantity.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl | rfl | rfl <;> rfl
  have quantityFalse : (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) cut =
      .ok false cut := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ cut = .ok () cut by rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, cut, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      cut (fun b u => b = false ∧ u = cut))) fun b after h => ?_
  obtain ⟨rfl, stateEq⟩ := h
  subst after
  simp only [Bool.false_eq_true, ite_false, Bool.and_false]
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := cut) (P := fun _ t => t = cut) (by
    rcases width with rfl | rfl | rfl | rfl <;> rfl) rfl)) fun _ u same => ?_
  subst u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1642)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ u f1 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1643)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ w f2 => ?_
  have ready := beforeQuantity.trans (f1.trans f2)
  have lrcpc : HaveLRCPC3Ext () w = .ok (featureAt w.regs .FEAT_LRCPC3) w := by
    rw [HaveLRCPC3Ext, feature_run]
  have highFirst : (do
      let _ ← HaveLRCPC3Ext ()
      pure false : SailM Bool) w = .ok false w := by
    rw [bind_okS lrcpc]
    rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, w, highFirst, rfl, rfl⟩ : Runs (do
      let _ ← HaveLRCPC3Ext (); pure false) w
      (fun b u => b = false ∧ u = w))) fun b out hb => ?_
  obtain ⟨rfl, outEq⟩ := hb
  subst out
  simp only [Bool.false_eq_true, ite_false]
  have first := lane 0 (by omega) false w ready.1 (stableFrame s w 0 ready initial)
  simp only [BitVec.add_zero] at first
  try rw [bind_assoc]
  refine normalOrTakenWith_bind first fun byte u hu => ?_
  obtain ⟨regs, valid⟩ := hu
  obtain ⟨draw, devPage⟩ := devpage2_run u
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, bumpState 1195 u, devPage, rfl, rfl⟩ :
      Runs (ConstrainUnpredictable .Unpredictable_DEVPAGE2) u
        (fun choice t => choice = (if Sail.Int.toNatChecked draw == 0 then .Constraint_FAULT else .Constraint_NONE) ∧
          t = bumpState 1195 u))) fun choice after post => ?_
  obtain ⟨rfl, same⟩ := post
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (P := fun _ t => t = bumpState 1195 u) (by split <;> rfl) rfl)) fun _ after same => ?_
  subst after
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
    (normalOrTakenWith_forIn 1 (n - 1) _ (fun i (_ : BitVec (n * 8)) t => t.regs = s.regs ∧ Stable i t)
      ?_ _ (bumpState 1195 u) ⟨regs, stableBump 1195 u 1 valid⟩ ?_) fun value final after => ?_
  · intro i lower upper bytes state post
    simp only [addInt_natCast]
    try rw [bind_assoc]
    refine normalOrTakenWith_bind (lane i (by omega) _ state post.1 post.2) fun next endState effect => ?_
    exact Or.inl ⟨_, _, rfl, _, rfl, effect⟩
  · rw [Int.toNatChecked_of_nonneg _ (by omega)]
    simp [RangeFold.boundsFrom]
    omega
  · rw [data.be]
    simp only [pure_bind]
    refine normalOrTakenWith_bind (normalOrTakenWith_of_run
      (⟨_, _, LdstKit.bigEndian_run final (by rw [after.1]; exact scope.execEL0)
        (by rw [after.1]; exact scope.aarch64) (by rw [after.1]; exact scope.noA32)
        (by rw [after.1]; exact scope.aa64el0), rfl⟩ :
      Runs (BigEndian .AccessType_GPR) final (fun _ t => t = LdstKit.bigEndState final))) fun _ endState same => ?_
    subst endState
    have frame := frame_bigEndState final
    exact Or.inl ⟨_, _, rfl, frame.1.trans after.1, stableFrame final _ _ frame after.2⟩

end IsaWitness.Std.Translate.Proof
