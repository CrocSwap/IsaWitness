/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloBit
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Whilelo
namespace IsaWitness.Chip.GB10.WhileloBits
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem loop {n : Nat} (lhs rhs : BitVec 64) (seed : BitVec n) (k : Nat) :
    let acc := (List.range' 0 k).foldl (fun b i => step 1 rhs i b) (true,lhs,seed)
    (acc.1 = true → acc.2.1.toNat = lhs.toNat + k) ∧
    (lhs.toNat + k < rhs.toNat → acc.1 = true) ∧
    ∀ j, j < k → j < n → acc.2.2.getLsbD j = decide (lhs.toNat + j < rhs.toNat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range'_1_concat,List.foldl_append,Nat.zero_add]
    let acc := (List.range' 0 k).foldl (fun b i => step 1 rhs i b) (true,lhs,seed)
    let active := acc.1 && ((acc.2.1.toNat : Int) <b (rhs.toNat : Int))
    have act : active = true ↔ lhs.toNat + k < rhs.toNat := by
      change (acc.1 && decide ((acc.2.1.toNat : Int) < (rhs.toNat : Int))) = true ↔ _
      rw [Bool.and_eq_true,decide_eq_true_eq,Int.ofNat_lt]
      constructor
      · rintro ⟨h,lt⟩
        exact (ih.1 h) ▸ lt
      · intro lt
        exact ⟨ih.2.1 lt,by rw [show acc.2.1.toNat = _ from ih.1 (ih.2.1 lt)]; exact lt⟩
    refine ⟨?_,?_,?_⟩
    · intro yes
      change (acc.2.1 + 1#64).toNat = _
      rw [BitVec.toNat_add,show acc.2.1.toNat = _ from ih.1 (ih.2.1 (act.mp yes))]
      have lt := act.mp yes
      have bound := rhs.isLt
      change (lhs.toNat + k + 1) % 2^64 = _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro lt
      exact act.mpr (by omega)
    · intro j small hj
      change (Fill.put k (if active then 1#1 else 0#1) acc.2.2).getLsbD j = _
      rw [put_bit _ _ _ _ hj]
      by_cases eq : j = k
      · subst j
        rw [ite_eq_left rfl]
        split
        · exact (decide_eq_true (act.mp ‹_›)).symm
        · exact (decide_eq_false (mt act.mpr ‹_›)).symm
      · rw [ite_eq_right eq]
        exact ih.2.2 j (by omega) hj

public theorem generate_compare {n : Nat} (lhs rhs : BitVec 64) (seed : BitVec n)
    (j : Nat) (hj : j < n) :
    (generate n 1 lhs rhs seed).getLsbD j = decide (lhs.toNat + j < rhs.toNat) :=
  (loop lhs rhs seed n).2.2 j hj hj

end IsaWitness.Chip.GB10.WhileloBits
