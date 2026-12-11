/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.PmullProgram
public import IsaWitness.Std.Kit.VectorHalves

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto.Pmull

private def put {size : Nat} (fill : Nat → BitVec size) (r : BitVec 128) (j : Nat) : BitVec 128 :=
  Sail.BitVec.updateSubrange' r (j * size) size (fill j)

-- CORE: after writing a lane, later lane writes preserve agreement at every bit it covered.
private theorem fold_agrees {size : Nat} (fill : Nat → BitVec size) (lanes : List Nat)
    (u v : BitVec 128) (i : Nat) (hi : i < 128) (agree : u.getLsbD i = v.getLsbD i) :
    (lanes.foldl (put fill) u).getLsbD i = (lanes.foldl (put fill) v).getLsbD i := by
  induction lanes generalizing u v with
  | nil => exact agree
  | cons j rest ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [put, VectorHalves.getWrite _ _ _ _ hi]
    rw [agree]

private theorem fold_covers {size : Nat} (fill : Nat → BitVec size) (lanes : List Nat)
    (u v : BitVec 128) (i : Nat) (hi : i < 128)
    (cover : ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
    (lanes.foldl (put fill) u).getLsbD i = (lanes.foldl (put fill) v).getLsbD i := by
  induction lanes generalizing u v with
  | nil => simp at cover
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨k, hk, covered⟩ := cover
    rcases List.mem_cons.mp hk with found | tail
    · subst k
      apply fold_agrees fill rest _ _ _ hi
      simp only [put, VectorHalves.getWrite _ _ _ _ hi, ite_eq_left covered]
    · exact ih _ _ ⟨k, tail, covered⟩

private theorem fill_bytes (fill : Nat → BitVec 16) (u v : BitVec 128) :
    (List.range' 0 8).foldl (put fill) u = (List.range' 0 8).foldl (put fill) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  apply fold_covers fill _ _ _ _ hbit
  refine ⟨bit / 16, ?_, by omega, by omega⟩
  rw [List.mem_range']
  exact ⟨bit / 16, by omega, by omega⟩

private theorem fill_whole (fill : Nat → BitVec 128) (u v : BitVec 128) :
    (List.range' 0 1).foldl (put fill) u = (List.range' 0 1).foldl (put fill) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  apply fold_covers fill _ _ _ _ hbit
  exact ⟨0, by decide, by simp, by simpa using hbit⟩

def math (w : ElementWidth) (a b : BitVec 64) : BitVec 128 :=
  (List.range' 0 w.lanes).foldl (fun v i => (productStep w.bits a b i v).2.2) 0

theorem math_from (w : ElementWidth) (a b : BitVec 64) (seed : BitVec 128) :
    (List.range' 0 w.lanes).foldl (fun v i => (productStep w.bits a b i v).2.2) seed = math w a b := by
  cases w with
  | byte =>
    let fill (i : Nat) : BitVec 16 := product 8 (element a i 8) (element b i 8)
    exact fill_bytes fill seed 0
  | doubleword =>
    let fill (i : Nat) : BitVec 128 := product 64 (element a i 64) (element b i 64)
    exact fill_whole fill seed 0

end IsaWitness.Std.Forms.Crypto.Pmull
