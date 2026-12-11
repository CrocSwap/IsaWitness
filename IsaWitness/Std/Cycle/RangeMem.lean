/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.RangeMem.Defs
import all IsaWitness.Std.Cycle.RangeMem.Defs
public import Std.Data.ExtHashMap

/-!
# Range-backed memory

`fillRange base n v m` backs the `n` bytes from `base` with the value `v` on top of `m`. Its lookups are given
symbolically (`fillRange_get?`), so a fully backed page (e.g. a page table of zeros) costs no per-byte decision.
-/

public section

namespace IsaWitness.Std.Cycle

theorem fillRange_succ (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) :
    fillRange base (n + 1) v m = (fillRange base n v m).insert (base + n) v := by
  simp only [fillRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Lookup in a filled range.** -/
theorem fillRange_getElem? (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) :
    (fillRange base n v m)[a]? = if base ≤ a ∧ a < base + n then some v else m[a]? := by
  induction n with
  | zero =>
    simp only [fillRange, List.range_zero, List.foldl_nil, Nat.add_zero]
    split <;> first | rfl | omega
  | succ n ih =>
    rw [fillRange_succ, Std.ExtHashMap.getElem?_insert, ih]
    by_cases h : base + n = a
    · subst h
      simp only [beq_self_eq_true, ite_true]
      split <;> first | rfl | omega
    · have hb : (base + n == a) = false := by simp [h]
      simp only [hb, Bool.false_eq_true, ite_false]
      split <;> split <;> first | rfl | omega

theorem fillRange_get? (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) :
    (fillRange base n v m).get? a = if base ≤ a ∧ a < base + n then some v else m.get? a :=
  fillRange_getElem? base n v m a

theorem fillRange_get?_in {base n : Nat} {v : BitVec 8} {m : Std.ExtHashMap Nat (BitVec 8)} {a : Nat}
    (h1 : base ≤ a) (h2 : a < base + n) : (fillRange base n v m).get? a = some v := by
  rw [fillRange_get?]; split <;> first | rfl | omega

theorem fillRange_get?_out {base n : Nat} {v : BitVec 8} {m : Std.ExtHashMap Nat (BitVec 8)} {a : Nat}
    (h : a < base ∨ base + n ≤ a) : (fillRange base n v m).get? a = m.get? a := by
  rw [fillRange_get?]; split <;> first | rfl | omega

/-- Non-vacuity: a filled page is backed at both ends, and nothing outside it is added. -/
example : ((fillRange 0x1000 4096 0#8 ∅).get? 0x1000) = some 0#8 ∧ ((fillRange 0x1000 4096 0#8 ∅).get? 0x1FFF) = some 0#8 ∧
    ((fillRange 0x1000 4096 0#8 ∅).get? 0x2000) = none :=
  ⟨fillRange_get?_in (by omega) (by omega), fillRange_get?_in (by omega) (by omega),
   by rw [fillRange_get?_out (by omega)]; exact Std.ExtHashMap.getElem?_empty⟩

end IsaWitness.Std.Cycle
