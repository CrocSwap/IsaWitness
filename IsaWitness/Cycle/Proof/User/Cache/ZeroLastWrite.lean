/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroRangeLog

@[expose] public noncomputable section

/-! # User Lane L3B (`M7 DcZvaV3`): `ZeroLastWrite` — `lastWrite` over zero byte logs (D1144) -/

namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

theorem lastWrite_nil (q : BitVec 64) : lastWrite [] q = none := rfl

theorem lastWrite_cons (a : BitVec 64 × BitVec 8) (W : List (BitVec 64 × BitVec 8))
    (q : BitVec 64) :
    lastWrite (a :: W) q = match lastWrite W q with
      | some v => some v
      | none => if a.1 = q then some a.2 else none := by
  simp only [lastWrite, List.reverse_cons]
  cases h : W.reverse.find? (fun p => p.1 == q) with
  | some p =>
    simp [List.find?_append, h]
  | none =>
    simp only [List.find?_append, h, List.find?_cons]
    by_cases heq : a.1 = q
    · simp [heq]
    · have hb : (a.1 == q) = false := beq_false_of_ne heq
      simp [heq, hb]

theorem lastWrite_append (W1 W2 : List (BitVec 64 × BitVec 8)) (q : BitVec 64) :
    lastWrite (W1 ++ W2) q = match lastWrite W2 q with
      | some v => some v
      | none => lastWrite W1 q := by
  simp only [lastWrite, List.reverse_append, List.find?_append]
  cases W2.reverse.find? (fun p => p.1 == q) <;> rfl

theorem lastWrite_none_of_not_mem {W : List (BitVec 64 × BitVec 8)} {q : BitVec 64}
    (h : ∀ p ∈ W, p.1 ≠ q) : lastWrite W q = none := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    rw [lastWrite_cons, ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    have ha : a.1 ≠ q := h a (List.mem_cons_self ..)
    simp [ha]

theorem lastWrite_some_zero_of_mem {W : List (BitVec 64 × BitVec 8)} {q : BitVec 64}
    (hz : ∀ p ∈ W, p.2 = 0) (hm : ∃ p ∈ W, p.1 = q) : lastWrite W q = some 0 := by
  induction W with
  | nil => obtain ⟨_, h, _⟩ := hm; cases h
  | cons a W ih =>
    rw [lastWrite_cons]
    by_cases hw : ∃ p ∈ W, p.1 = q
    · rw [ih (fun p hp => hz p (List.mem_cons_of_mem _ hp)) hw]
    · rw [lastWrite_none_of_not_mem (fun p hp heq => hw ⟨p, hp, heq⟩)]
      obtain ⟨p, hp, hpeq⟩ := hm
      rcases List.mem_cons.1 hp with rfl | hrest
      · simp [hpeq, hz p (List.mem_cons_self ..)]
      · exact absurd ⟨p, hrest, hpeq⟩ hw

theorem lastWrite_zeroLog {M : Nat} (va : BitVec 64) (n : Nat) (q : BitVec 64)
    (fit : va.toNat + n ≤ 2 ^ 64) :
    lastWrite (byteWrites va (0 : BitVec M) n) q =
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then some 0 else none := by
  by_cases hc : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n
  · simp only [hc]
    refine lastWrite_some_zero_of_mem (fun p hp => mem_byteWrites_zero hp) ?_
    refine ⟨(va + BitVec.ofNat 64 (q.toNat - va.toNat), 0), ?_, ?_⟩
    · rw [byteWrites_zero_eq]
      exact List.mem_map.2 ⟨q.toNat - va.toNat, List.mem_range.2 (by omega), rfl⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hlt : q.toNat - va.toNat < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [hc]
    refine lastWrite_none_of_not_mem fun p hp heq => ?_
    rw [byteWrites_zero_eq] at hp
    obtain ⟨i, hi, hpEq⟩ := List.mem_map.1 hp
    have hi' : i < n := List.mem_range.1 hi
    have hp1 : p.1 = va + BitVec.ofNat 64 i := by rw [← hpEq]
    have hto : p.1.toNat = va.toNat + i := by
      rw [hp1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [heq] at hto
    omega

end IsaWitness.Cycle.Proof.User.Cache
