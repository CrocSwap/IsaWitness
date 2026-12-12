/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys
public import IsaWitness.Std.Base.Inventory.Enum
import all IsaWitness.Std.Base.Inventory.Enum.Defs
import all IsaWitness.Std.Base.Inventory.Defs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

/-- A collision would make the check fail. No injectivity of this encoding
on arbitrary strings is assumed. Reading bytes avoids UTF-8 decoding in the kernel. -/
private def code (f : Form) : Nat :=
  f.name.toByteArray.data.toList.foldl (fun n c => 131 * n + c.toNat) 0

private def unique : List Form → Bool
  | [] => true
  | x :: xs => xs.all (fun y => code x != code y) && unique xs

private def buckets : Nat → List Form → Bool
  | 0, xs => unique xs
  | n+1, xs =>
    buckets n (xs.filter (fun x => (code x).testBit n)) &&
    buckets n (xs.filter (fun x => !(code x).testBit n))

private theorem unique_sound {x y : Form} (e : code x = code y)
    {xs : List Form} (h : unique xs = true) (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [unique, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    rcases List.mem_cons.mp hx with rfl | hxm <;> rcases List.mem_cons.mp hy with rfl | hym
    · rfl
    · exact (h.1 _ hym e).elim
    · exact (h.1 _ hxm e.symm).elim
    · exact ih h.2 hxm hym

private theorem buckets_sound {x y : Form} (e : code x = code y)
    {n : Nat} {xs : List Form} (h : buckets n xs = true) (hx : x ∈ xs) (hy : y ∈ xs) : x = y := by
  induction n generalizing xs with
  | zero => exact unique_sound e h hx hy
  | succ n ih =>
    simp only [buckets, Bool.and_eq_true] at h
    cases bit : (code y).testBit n with
    | false =>
      exact ih h.2 (List.mem_filter.mpr ⟨hx, by simp [e, bit]⟩)
        (List.mem_filter.mpr ⟨hy, by simp [bit]⟩)
    | true =>
      exact ih h.1 (List.mem_filter.mpr ⟨hx, by simp [e, bit]⟩)
        (List.mem_filter.mpr ⟨hy, bit⟩)

set_option maxRecDepth 100000 in
private theorem checked : buckets 7 Form.all = true := by decide +kernel

/-- The 786 legacy names are distinct even without decoder-group information. -/
theorem formName_injective : Function.Injective Form.name := by
  intro x y h
  have e : code x = code y := by unfold code; rw [h]
  exact buckets_sound e checked (Form.mem_all x) (Form.mem_all y)

/-- Any decoder-group assignment preserves the legacy form identity. -/
theorem legacyKey_injective (group : Form → String) : Function.Injective (legacyKey group) := by
  intro x y h
  exact formName_injective (congrArg Key.root h)

end
end IsaWitness.Std.RegistryV2.Bind
