/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.Sha1Math
public import IsaWitness.Std.Forms.Crypto.Sha256ScheduleLoop

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto.Sha256

def pack (a b c d : BitVec 32) : BitVec 128 := d +++ c +++ b +++ a

def schedule0 (d n : BitVec 128) : BitVec 128 :=
  let t := Sail.BitVec.extractLsb n 31 0 +++ Sail.BitVec.extractLsb d 127 32
  pack (su0Word d t 0) (su0Word d t 1) (su0Word d t 2) (su0Word d t 3)

def schedule1 (d n m : BitVec 128) : BitVec 128 :=
  let t0 := Sail.BitVec.extractLsb m 31 0 +++ Sail.BitVec.extractLsb n 127 32
  let t1 := Sail.BitVec.extractLsb m 127 64
  let a := su1lowWord d t0 t1 0
  let b := su1lowWord d t0 t1 1
  let low : BitVec 64 := b +++ a
  pack a b (su1highWord d t0 low 2) (su1highWord d t0 low 3)

theorem lowWords (seed : BitVec 128) (a b : BitVec 32) :
    Sail.BitVec.extractLsb (insert (insert seed 0 32 a) 1 32 b) 63 0 = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi128 : i < 128 := by omega
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 32 then a.getLsbD i else b.getLsbD (i - 32) := BitVec.getLsbD_append
  change _ = (BitVec.append b a).getLsbD i
  change (BitVec.extractLsb' 0 64
    (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' seed 0 32 a) 32 32 b)).getLsbD i = _
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    Nat.add_zero, Sha1.getWordInsert _ _ _ _ hi128, appendLsb]
  by_cases hlo : i < 32
  · simp only [ite_eq_left hlo, ite_eq_left (show 0 ≤ i ∧ i < 0 + 32 by omega),
      ite_eq_right (show ¬ 32 ≤ i by omega), and_true, Nat.sub_zero]
  · simp only [ite_eq_right hlo, ite_eq_left (show 32 ≤ i by omega), and_true]

theorem pack_words (seed : BitVec 128) (a b c d : BitVec 32) :
    insert (insert (insert (insert seed 0 32 a) 1 32 b) 2 32 c) 3 32 d = pack a b c d :=
  Sha1.replaceWords seed a b c d

theorem schedule0_fold (d n seed : BitVec 128) (elt : BitVec 32) :
    let t := Sail.BitVec.extractLsb n 31 0 +++ Sail.BitVec.extractLsb d 127 32
    ((List.range' 0 4).foldl (fun (acc : ScheduleAcc) lane =>
      (small0 (element t lane 32), insert acc.2 lane 32 (su0Word d t lane))) (elt, seed)).2 =
      schedule0 d n := by
  exact pack_words _ _ _ _ _

theorem schedule1_fold (d n m seed : BitVec 128) (elt : BitVec 32) :
    let t0 := Sail.BitVec.extractLsb m 31 0 +++ Sail.BitVec.extractLsb n 127 32
    let t1 := Sail.BitVec.extractLsb m 127 64
    let low := (List.range' 0 2).foldl (fun (acc : ScheduleAcc) lane =>
      (su1lowWord d t0 t1 lane, insert acc.2 lane 32 (su1lowWord d t0 t1 lane))) (elt, seed)
    let t1' := Sail.BitVec.extractLsb low.2 63 0
    ((List.range' 2 2).foldl (fun (acc : ScheduleAcc) lane =>
      (su1highWord d t0 t1' lane, insert acc.2 lane 32 (su1highWord d t0 t1' lane))) low).2 =
      schedule1 d n m := by
  let t0 := Sail.BitVec.extractLsb m 31 0 +++ Sail.BitVec.extractLsb n 127 32
  let t1 := Sail.BitVec.extractLsb m 127 64
  let a := su1lowWord d t0 t1 0
  let b := su1lowWord d t0 t1 1
  let low := insert (insert seed 0 32 a) 1 32 b
  change insert (insert low 2 32 (su1highWord d t0 (Sail.BitVec.extractLsb low 63 0) 2)) 3 32
    (su1highWord d t0 (Sail.BitVec.extractLsb low 63 0) 3) = _
  have h : Sail.BitVec.extractLsb low 63 0 = b +++ a := lowWords seed a b
  rw [h]
  exact pack_words _ _ _ _ _

end IsaWitness.Std.Forms.Crypto.Sha256
