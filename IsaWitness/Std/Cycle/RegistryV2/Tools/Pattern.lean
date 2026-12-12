/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.PatternTest
public import IsaWitness.Std.Cycle.RegistryV2.Separated
public import IsaWitness.Std.Cycle.RegistryV2.Tools.First

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {model : String} {rows : List (Pattern model)} {w : BitVec 32} {floor : Int}

theorem active_unique (sep : separated rows = true)
    {a b : Pattern model} (ha : a ∈ rows) (hb : b ∈ rows)
    (xa : a.active w floor) (xb : b.active w floor) : a.key = b.key := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp sep a ha) b hb
  rcases Bool.or_eq_true_iff.mp h with eq | neq
  · exact of_decide_eq_true eq
  · apply False.elim
    apply of_decide_eq_true neq
    rw [← xa.2, ← xb.2, BitVec.and_assoc, BitVec.and_assoc,
      BitVec.and_comm a.descriptor.mask b.descriptor.mask]

theorem pattern_selected {k : Key model} :
    firstActive w floor (rows.map Pattern.clause) = some k →
    ∃ p ∈ rows, p.active w floor ∧ p.key = k := by
  intro hit
  obtain ⟨pre, c, post, eq, _, hs, hg, hk⟩ := (first_hit _).mp hit
  have mem : c ∈ rows.map Pattern.clause := by rw [eq]; simp
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  exact ⟨p, hp, ⟨hs, of_decide_eq_true hg⟩, hk⟩

theorem pattern_first (sep : separated rows = true) {a : Pattern model}
    (ha : a ∈ rows) (xa : a.active w floor) :
    firstActive w floor (rows.map Pattern.clause) = some a.key := by
  cases h : firstActive w floor (rows.map Pattern.clause) with
  | none =>
    exact False.elim (((first_none _).mp h a.clause (List.mem_map.mpr ⟨a, ha, rfl⟩))
      ⟨xa.1, decide_eq_true xa.2⟩)
  | some k =>
    obtain ⟨b, hb, xb, rfl⟩ := pattern_selected h
    exact congrArg some (active_unique sep hb ha xb xa)

end
end IsaWitness.Std.RegistryV2
