/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section

/-! # User Lane L3A (M5/M8): `WalkFold` — pure memory fold / `applyUpdate` locality lemmas -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem fold_bytes_outside (ws : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    {a : Nat} (hout : ∀ w ∈ ws, w.1 ≠ a) :
    (ws.foldl (fun acc w => acc.insert w.1 w.2) m).get? a = m.get? a := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    have hne : w.1 ≠ a := hout w (List.mem_cons_self ..)
    have hrest : ∀ x ∈ ws, x.1 ≠ a := fun x hx => hout x (List.mem_cons_of_mem w hx)
    simp only [List.foldl_cons]
    rw [ih (m.insert w.1 w.2) hrest]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      beq_iff_eq, hne, ↓reduceIte]

theorem fold_bytes_dom_mono (ws : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8))
    {a : Nat} (h : (m.get? a).isSome) :
    ((ws.foldl (fun acc w => acc.insert w.1 w.2) m).get? a).isSome := by
  induction ws generalizing m with
  | nil => exact h
  | cons w ws ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · simpa [Std.ExtHashMap.get?_eq_getElem?] using h

private theorem foldl_insert_congr {α : Type} (l : List α) (k : α → Nat) (v : α → BitVec 8)
    (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) (heq : m₁.get? a = m₂.get? a) :
    (l.foldl (fun m x => m.insert (k x) (v x)) m₁).get? a =
    (l.foldl (fun m x => m.insert (k x) (v x)) m₂).get? a := by
  induction l generalizing m₁ m₂ with
  | nil => exact heq
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · simpa [Std.ExtHashMap.get?_eq_getElem?] using heq

private theorem foldl_insert_dom_mono {α : Type} (l : List α) (k : α → Nat) (v : α → BitVec 8)
    (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)) (a : Nat)
    (hdom : (m₁.get? a).isSome → (m₂.get? a).isSome) :
    ((l.foldl (fun m x => m.insert (k x) (v x)) m₁).get? a).isSome →
    ((l.foldl (fun m x => m.insert (k x) (v x)) m₂).get? a).isSome := by
  induction l generalizing m₁ m₂ with
  | nil => exact hdom
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · exact fun _ => rfl
    · simpa [Std.ExtHashMap.get?_eq_getElem?] using hdom

theorem applyUpdate_get?_congr (ee : Bool) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (a : Nat) (heq : m₁.get? a = m₂.get? a) :
    (applyUpdate ee m₁ u).get? a = (applyUpdate ee m₂ u).get? a := by
  cases u with
  | none => exact heq
  | some lu =>
    exact foldl_insert_congr (List.range 8) (fun i => lu.addr + i)
      (fun i => BitVec.ofNat 8 (lu.new.toNat >>> (8 * (if ee then 7 - i else i)))) m₁ m₂ a heq

theorem update_dom_mono (ee : Bool) (m₁ m₂ : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (a : Nat) (hdom : (m₁.get? a).isSome → (m₂.get? a).isSome) :
    ((applyUpdate ee m₁ u).get? a).isSome → ((applyUpdate ee m₂ u).get? a).isSome := by
  cases u with
  | none => exact hdom
  | some lu =>
    exact foldl_insert_dom_mono (List.range 8) (fun i => lu.addr + i)
      (fun i => BitVec.ofNat 8 (lu.new.toNat >>> (8 * (if ee then 7 - i else i)))) m₁ m₂ a hdom

theorem readWordLE_congr {m₁ m₂ : Std.ExtHashMap Nat (BitVec 8)} {pa : Nat}
    (h : ∀ i < 4, m₁.get? (pa + i) = m₂.get? (pa + i)) :
    readWordLE m₁ pa = readWordLE m₂ pa := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  rw [Nat.add_zero] at h0
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h0 h1 h2 h3
  simp only [readWordLE, Std.ExtHashMap.getD_eq_getD_getElem?, h0, h1, h2, h3]

end IsaWitness.Cycle.Proof.User.Translation
