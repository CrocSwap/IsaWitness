/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.Join

public section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

private theorem uniqueImageL {α : Type} {xs : List Nat} (f : Nat → α)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) (unique : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons i xs ih =>
    obtain ⟨away, rest⟩ := List.nodup_cons.mp unique
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
      have e := inj j (by simp [hj]) i (by simp) eq
      exact away (e ▸ hj)
    · exact ih (fun j hj k hk => inj j (by simp [hj]) k (by simp [hk])) rest

theorem loadRowCount {α : Type} [BEq α] [LawfulBEq α] {xs : List α}
    (unique : xs.Nodup) (a : α) : xs.count a ≤ 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨away, rest⟩ := List.nodup_cons.mp unique
    by_cases eq : i = a
    · subst i
      simp [List.count_eq_zero_of_not_mem away]
    · simpa [List.count_cons, eq] using ih rest

theorem loadDistinct {p : BytePlan} {ids : List Nat} (vl : p.vlBits = 128)
    (sub : ∀ i ∈ ids, i ∈ p.lanes) (unique : ids.Nodup) :
    (p.rows false ids).Nodup ∧ ((p.rows false ids).map Prod.fst).Nodup := by
  have bound (i) (hi : i ∈ ids) : i < 2^64 := by
    have h := List.mem_range.mp (List.mem_filter.mp (sub i hi)).1
    rw [vl] at h
    exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.div_le_self _ _) (by decide))
  have inj (i) (hi : i ∈ ids) (j) (hj : j ∈ ids)
      (eq : (p.va i).toNat = (p.va j).toNat) : i = j := by
    have e := congrArg (fun v => v - p.base) (BitVec.eq_of_toNat_eq eq)
    change p.base + BitVec.ofNat 64 i - p.base = p.base + BitVec.ofNat 64 j - p.base at e
    rw [BitVec.add_comm p.base, BitVec.add_comm p.base, BitVec.add_sub_cancel,
      BitVec.add_sub_cancel] at e
    have h := congrArg BitVec.toNat e
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound i hi),
      Nat.mod_eq_of_lt (bound j hj)] using h
  rw [BytePlan.rows, List.map_map]
  constructor <;> apply uniqueImageL _ _ unique <;>
    intro i hi j hj h <;> apply inj i hi j hj <;> simpa using h

end IsaWitness.Std.SveV1
