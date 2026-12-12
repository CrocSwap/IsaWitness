/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Realized

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

variable {R : Type} {base : Snapshot (fun k : Key model => Entry k) R}

/-- Each of the eight masks has a concrete witness at the initial floor. -/
theorem key_realized {k : Key model} (hk : k ∈ keys) :
    ∃ q, (decoder R).source q (some k) := by
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let t : Pattern model := ⟨cntbKey, cntb⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active cntb.value (-1) := ⟨of_decide_eq_true rfl, by
      change cntb.value &&& cntb.mask = cntb.value
      decide +kernel⟩
    exact ⟨⟨cntb.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨dupKey, dup⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active dup.value (-1) := ⟨of_decide_eq_true rfl, by
      change dup.value &&& dup.mask = dup.value
      decide +kernel⟩
    exact ⟨⟨dup.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨ptrueKey, ptrue⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active ptrue.value (-1) := ⟨of_decide_eq_true rfl, by
      change ptrue.value &&& ptrue.mask = ptrue.value
      decide +kernel⟩
    exact ⟨⟨ptrue.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨whileloKey, whilelo⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active whilelo.value (-1) := ⟨of_decide_eq_true rfl, by
      change whilelo.value &&& whilelo.mask = whilelo.value
      decide +kernel⟩
    exact ⟨⟨whilelo.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨ld1bBiKey, ld1bBi⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active ld1bBi.value (-1) := ⟨of_decide_eq_true rfl, by
      change ld1bBi.value &&& ld1bBi.mask = ld1bBi.value
      decide +kernel⟩
    exact ⟨⟨ld1bBi.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨ld1bBrKey, ld1bBr⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active ld1bBr.value (-1) := ⟨of_decide_eq_true rfl, by
      change ld1bBr.value &&& ld1bBr.mask = ld1bBr.value
      decide +kernel⟩
    exact ⟨⟨ld1bBr.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨st1bBiKey, st1bBi⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active st1bBi.value (-1) := ⟨of_decide_eq_true rfl, by
      change st1bBi.value &&& st1bBi.mask = st1bBi.value
      decide +kernel⟩
    exact ⟨⟨st1bBi.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩
  · let t : Pattern model := ⟨st1bBrKey, st1bBr⟩
    have mem : t ∈ patterns := by simp [patterns, t]
    have ha : t.active st1bBr.value (-1) := ⟨of_decide_eq_true rfl, by
      change st1bBr.value &&& st1bBr.mask = st1bBr.value
      decide +kernel⟩
    exact ⟨⟨st1bBr.value, -1, t, mem, ha⟩, t, mem, ha, rfl⟩

/-- The standalone eight-entry snapshot has no unreachable registrations. -/
theorem realized (p : Programs) :
    Realized (decoder R) (install (fun _ => none) p) := by
  intro k e he
  apply key_realized
  by_cases h : k ∈ keys
  · exact h
  rw [lookup_outside p h] at he
  cases he

theorem enabled_iff (p : Programs) {k : Key model} :
    (∃ e, lookup (install (fun _ => none : Snapshot (fun j : Key model => Entry j) R) p)
      k = some e) ↔ k ∈ keys := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨q, hq⟩ := realized p k e he
    exact selected_in ((partition.exactPath q _).mp hq)
  · exact installed p

end Sve

end
end IsaWitness.Std.RegistryV2
