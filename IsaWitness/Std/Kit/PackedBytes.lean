/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.PackedBytes.Defs
import all IsaWitness.Std.Kit.PackedBytes.Defs
public import IsaWitness.Std.Kit.RangeFold

@[expose] public section

-- CORE: a complete byte write has no dependency on the destination's initialization draw.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.PackedBytes

theorem get_writeByte {width pos : Nat} (h : pos < width) (value : Nat → BitVec 8) (i : Nat) (acc : BitVec width) :
    (writeByte value i acc).getLsbD pos =
      if 8 * i ≤ pos ∧ pos < 8 * i + 8 then (value i).getLsbD (pos - 8 * i)
      else acc.getLsbD pos := by
  simp only [writeByte, Sail.set_slice, Sail.BitVec.updateSubrange', BitVec.zeroExtend,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, h, decide_true, Bool.true_and]
  by_cases lo : pos < 8 * i
  · have hn : ¬ 8 * i ≤ pos := by omega
    simp [lo, hn]
  by_cases hi : pos < 8 * i + 8
  · have h₁ : 8 * i ≤ pos := by omega
    have h₂ : pos - 8 * i < 8 := by omega
    have h₃ : pos - 8 * i < width := by omega
    simp [lo, hi, h₁, h₂, h₃]
  · have h₂ : ¬ pos - 8 * i < 8 := by omega
    have hb : (value i).getLsbD (pos - 8 * i) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h₂]
    simp [lo, hi, h₂, hb]

private theorem fold_agree {width pos : Nat} (h : pos < width) (value : Nat → BitVec 8)
    (left right : BitVec width) (lanes : List Nat)
    (covered : left.getLsbD pos = right.getLsbD pos ∨ ∃ i ∈ lanes, 8 * i ≤ pos ∧ pos < 8 * i + 8) :
    (lanes.foldl (fun acc i => writeByte value i acc) left).getLsbD pos =
      (lanes.foldl (fun acc i => writeByte value i acc) right).getLsbD pos := by
  induction lanes generalizing left right with
  | nil => simpa using covered
  | cons i rest ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases covered with agree | ⟨j, hj, hj'⟩
    · left
      simp only [get_writeByte h, agree]
    · rcases List.mem_cons.mp hj with rfl | hmem
      · left
        simp [get_writeByte h, hj']
      · exact Or.inr ⟨j, hmem, hj'⟩

theorem fold_seed {width count : Nat} (h : width ≤ 8 * count) (value : Nat → BitVec 8) (init : BitVec width) :
    fold count value init = fold count value 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro pos hp
  apply fold_agree hp
  right
  refine ⟨pos / 8, ?_, by omega, by omega⟩
  rw [List.mem_range']
  exact ⟨pos / 8, by omega, by simp⟩

end IsaWitness.Std.PackedBytes
