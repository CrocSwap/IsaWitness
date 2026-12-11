/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Forms.Reversal.Bit.Defs
import all IsaWitness.Std.Forms.Reversal.Bit.Defs
public import IsaWitness.Std.Kit.RangeFold
public import IsaWitness.Std.Kit.GprResult
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32 rd64_agree rd32_agree writeX64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Reversal.Bit

-- CORE: a Sail bit update changes the selected bit and leaves each other bit intact.
theorem get_update {w dst i : Nat} (old : BitVec w) (b : Bool) (hi : i < w) :
    (Sail.BitVec.update old dst (BitVec.ofBool b)).getLsbD i = if i = dst then b else old.getLsbD i := by
  by_cases he : i = dst
  · subst dst
    simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool]
  · have hn : ¬ i - dst < 1 ∨ i < dst := by omega
    rcases hn with hn | hn
    · have h0 : i - dst ≠ 0 := by omega
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool, he, hn, h0]
    · simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.zeroExtend, hi,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofBool, he, hn]

-- CORE: the bit update fold covers every destination and the initial value is overwritten.
theorem fold_reverse {w : Nat} (src init : BitVec w) :
    (List.range w).foldl (fun v i => step src i v) init = src.reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hr : ∀ (indices : List Nat) (v : BitVec w), (∀ k ∈ indices, k < w) →
      ((indices.foldl (fun v k => step src k v) v).getLsbD i) =
        if w - 1 - i ∈ indices then src.getLsbD (w - 1 - i) else v.getLsbD i := by
    intro indices
    induction indices with
    | nil => simp
    | cons k ks ih =>
      intro v within
      rw [List.foldl_cons, ih _ (fun j hj => within j (List.mem_cons_of_mem _ hj))]
      have hk := within k (List.Mem.head _)
      have he : i = w - 1 - k ↔ w - 1 - i = k := by omega
      simp only [step, get_update _ _ hi, List.mem_cons, he]
      by_cases hm : w - 1 - i ∈ ks <;> by_cases hd : w - 1 - i = k <;> simp [hm, hd]
  rw [hr _ _ (fun _ h => List.mem_range.mp h), BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  have hm : w - 1 - i ∈ List.range w := List.mem_range.mpr (by omega)
  simp [hi, hm]

theorem bitLoop_run {w : Nat} (src init : BitVec w) (s : State) :
    (forIn (m := SailM) (RangeFold.bounds w) init (fun i v =>
      pure (.yield (Sail.BitVec.update v (Sail.Int.toNatChecked (((w : Int) - 1) - i))
        (ArmFull.Functions.Bit (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src (Sail.Int.toNatChecked i)]))))))) s =
      .ok src.reverse s := by
  rw [RangeFold.run w _ (step src)]
  · rw [← List.range_eq_range', fold_reverse]
  · intro i hi v st
    have hi0 : 0 ≤ (i : Int) := by omega
    have hi_eq : Sail.Int.toNatChecked (i : Int) = i := by
      rw [Sail.Int.toNatChecked, ite_eq_left hi0]
      rfl
    erw [hi_eq]
    have hn : 0 ≤ ((w : Int) - 1) - (i : Int) := by omega
    have hp : (((w : Int) - 1) - (i : Int)) = ((w - 1 - i : Nat) : Int) := by omega
    have hb (b : Bool) : ArmFull.Functions.Bit (BitVec.ofBool b) = BitVec.ofBool b := by cases b <;> rfl
    simp only [Sail.Int.toNatChecked, Int.toNatChecked, hn, ↓reduceIte, hp, Int.toNat_natCast,
      hi0, Int.natCast_nonneg, IsaWitness.Std.Decode.singletonAccess src i hi, hb, step, pure, EStateM.pure]

theorem modelLoop_run {w : Nat} (hw : 0 < w) (src init : BitVec w) (s : State) :
    (forIn (m := SailM) [0:Sail.Int.toNatChecked ((w : Int) - 1):1]i init (fun i v =>
      pure (.yield (Sail.BitVec.update v (Sail.Int.toNatChecked (((w : Int) - 1) - i))
        (ArmFull.Functions.Bit (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access src (Sail.Int.toNatChecked i)]))))))) s =
      .ok src.reverse s := by
  have he : (Sail.Int.toNatChecked ((w : Int) - 1) : Int) = (w : Int) - 1 := by
    have h : 0 ≤ (w : Int) - 1 := by omega
    simp only [Sail.Int.toNatChecked, ite_eq_left h, Int.toNat_of_nonneg h]
  have range : ([0:Sail.Int.toNatChecked ((w : Int) - 1):1]i : IntRange) = RangeFold.bounds w := by
    unfold RangeFold.bounds
    congr
  rw [range]
  exact bitLoop_run src init s

private theorem castSame {n : Nat} (v : BitVec n) : (Sail.BitVec.castWidth v : BitVec n) = v := by
  simp [BitVec.castWidth]

theorem body_run (x : Operands) (s : State) :
    body x s = .ok () { BtiStep.bumpsState sites s with regs := writeX64 x.Rd (result x s.regs) s.regs } := by
  rcases x with ⟨wide, Rd, Rn⟩
  unfold body
  cases wide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    simp (config := {decide := true}) only [execute_aarch64_instrs_integer_arithmetic_rbit,
      bind, EStateM.bind, Functor.map, EStateM.map, PreSail.occLabel, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, PreSail.undefined_bitvector_at, PreSail.chooseAt, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get, castSame, x_read64_total_spec _ _ Rn.isLt, x_read32_total_spec _ _ Rn.isLt,
      ↓reduceIte]
    first
    | erw [modelLoop_run (by decide : 0 < 32)]
    | erw [modelLoop_run (by decide : 0 < 64)]
    simp only [x_write64_total_spec _ _ _ Rd.isLt, x_write32_total_spec _ _ _ Rd.isLt,
      sites, BtiStep.bumpsState, List.foldl, bumpState, result, rd64, rd32, writeX64, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : Rd.toNat = 31 <;> simp only [hd, ↓reduceIte] <;> rfl

theorem exec_eq {F : Type} (operands : F → Operands) :
    BtiStep.ExecEq (fun x => body (operands x)) (execSpec operands) := by
  intro x s _
  simp only [execSpec, GprResult.execSpec, GprResult.run, body_run]

end IsaWitness.Std.Forms.Reversal.Bit
