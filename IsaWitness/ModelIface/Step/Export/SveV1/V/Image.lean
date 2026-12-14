/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.V.Word

public section
namespace IsaWitness.Std.SveV1.WordImage
open IsaWitness.ModelIface.Model Translate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

private theorem fillRange_succ (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) :
    fillRange base (n + 1) v m = (fillRange base n v m).insert (base + n) v := by
  simp only [fillRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Lookup in a filled range.** -/
private theorem fillRange_getElem? (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8))
    (a : Nat) :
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

private theorem fillRange_get? (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8))
    (a : Nat) :
    (fillRange base n v m).get? a = if base ≤ a ∧ a < base + n then some v else m.get? a :=
  fillRange_getElem? base n v m a

private theorem get?_baseMem (x : Nat) : baseMem.get? x = baseLookup x := by
  unfold baseMem baseLookup
  rw [fillRange_get?, fillRange_get?]
  have he : (∅ : Std.ExtHashMap Nat (BitVec 8)).get? x = none := Std.ExtHashMap.getElem?_empty
  rw [he]
  repeat' split
  all_goals first | rfl | (exfalso; omega)

theorem get?_st (u : BitVec 32) (x : Nat) : (st u).mem.get? x = lookup u x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m).get? x =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) (m.get? x) from
    (this (image u) baseMem).trans (by rw [get?_baseMem]; rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]

theorem memOf_st (u : BitVec 32) : memOf (st u) = fun a => (lookup u a).getD 0 := by
  funext a
  show (st u).mem.getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_st]

theorem latePairFrame (x : Nat) :
    (st 0xa400a000).mem.get? x ≠ (st 0xe400e000).mem.get? x ↔
      x = 0x20001 ∨ x = 0x20003 := by
  rw [get?_st, get?_st]
  by_cases outside : ¬ (0x20000 ≤ x ∧ x < 0x20000 + 8)
  · let step := fun (v : Option (BitVec 8)) (p : Nat × BitVec 8) =>
      if p.1 = x then some p.2 else v
    have unchanged (v : BitVec 64) (prior : Option (BitVec 8)) :
        (bytes (0x20000, v)).foldl step prior = prior := by
      have miss (i : Nat) (h : i < 8) : 0x20000 + i ≠ x := by omega
      have range : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
      simp only [bytes, range, List.map, List.foldl, step, miss 0 (by decide),
        miss 1 (by decide), miss 2 (by decide), miss 3 (by decide), miss 4 (by decide),
        miss 5 (by decide), miss 6 (by decide), miss 7 (by decide), ite_false]
    have same : lookup 0xa400a000 x = lookup 0xe400e000 x := by
      unfold lookup image descs
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_append]
      exact (unchanged _ _).trans (unchanged _ _).symm
    exact iff_of_false (fun diff => diff same) (by omega)
  have h : x = 0x20000 ∨ x = 0x20001 ∨ x = 0x20002 ∨ x = 0x20003 ∨
      x = 0x20004 ∨ x = 0x20005 ∨ x = 0x20006 ∨ x = 0x20007 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem latePairRegs :
    (st 0xa400a000).regs = (st 0xe400e000).regs := rfl

end IsaWitness.Std.SveV1.WordImage
