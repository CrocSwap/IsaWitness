/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorLogical.RegisterProgram
public import IsaWitness.Std.Kit.BitLaneFold
public import IsaWitness.Std.Arch.VectorPermute.Layout.Defs
import all IsaWitness.Std.Arch.VectorPermute.Layout.Defs

@[expose] public section

open Sail
open IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorPermute

namespace Layout

theorem width_pos {wide : Bool} (l : Layout wide) : 0 < l.bits := by cases l <;> simp [bits]

theorem covers {wide : Bool} (l : Layout wide) : l.lanes * l.bits = dataSize wide := by
  cases l
  case doubleword => decide
  all_goals cases wide <;> decide

theorem lanes_eq {wide : Bool} (l : Layout wide) : l.lanes = dataSize wide / l.bits := by
  cases l
  case doubleword => decide
  all_goals cases wide <;> decide

theorem srcBound {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * l.bits ≤ dataSize wide := by
  rw [← l.covers]
  exact Nat.mul_le_mul_right _ hi

theorem pairBound {wide : Bool} (l : Layout wide) (p : Nat) (hp : p < l.pairs) (high : Bool) :
    2 * p + high.toNat < l.lanes := by
  cases high <;> simp [lanes, Bool.toNat] <;> omega

theorem zipBound {wide : Bool} (l : Layout wide) (p : Nat) (hp : p < l.pairs) (high : Bool) :
    high.toNat * l.pairs + p < l.lanes := by
  cases high <;> simp [lanes, Bool.toNat] <;> omega

theorem unzipBound {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) (high : Bool) :
    (2 * i + high.toNat + 1) * l.bits ≤ dataSize wide * 2 := by
  rw [← l.covers, Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  cases high <;> simp [Bool.toNat] <;> omega

end Layout

-- CORE: the list of pairs traverses the same output lanes as the full list.
theorem fold_pairs {α : Type} (step : α → Nat → α) (count start : Nat) (init : α) :
    (List.range' start count).foldl (fun acc j => step (step acc (2 * j)) (2 * j + 1)) init =
      (List.range' (2 * start) (2 * count)).foldl step init := by
  induction count generalizing start init with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ, List.foldl_cons, ih]
    have two : 2 * (start + 1) = 2 * start + 1 + 1 := by omega
    have countTwo : 2 * (count + 1) = (2 * count + 1) + 1 := by omega
    rw [two, countTwo, List.range'_succ, List.foldl_cons, List.range'_succ, List.foldl_cons]

theorem fold_packed {wide : Bool} (l : Layout wide) (fill : Nat → BitVec l.bits)
    (seed : BitVec (dataSize wide)) :
    (List.range' 0 l.lanes).foldl (fun r j => VectorLanes.insert r j l.bits (fill j)) seed =
      packed l fill := by
  have update : (fun r j => VectorLanes.insert (w := dataSize wide) r j l.bits (fill j)) =
      fun r j => Sail.BitVec.updateSubrange' r (j * l.bits) l.bits (fill j) :=
    funext fun r => funext fun j => VectorLanes.insert_aligned r j l.bits l.width_pos (fill j)
  rw [packed, update]
  exact VectorLanes.fold_seed fill l.width_pos l.covers seed 0

end IsaWitness.Std.Forms.VectorPermute
