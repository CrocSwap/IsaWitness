/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Reentry
public import IsaWitness.Std.Cycle.RegistryV2.RetryWitnessed

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

namespace Sve

private theorem rank_consistent {a b : Pattern model} (ha : a ∈ patterns)
    (hb : b ∈ patterns) (hk : a.key = b.key) :
    a.descriptor.seeIndex = b.descriptor.seeIndex := by
  have check : (patterns.all fun p => patterns.all fun q =>
      decide (p.key = q.key → p.descriptor.seeIndex = q.descriptor.seeIndex)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb) hk

/-- At the same word every mask hit is already below or at the new floor.
Absence here is only about this batch. It is not an architectural terminal. -/
theorem no_above {t : Pattern model} (ht : t ∈ patterns)
    {w : BitVec 32} {floor : Int} (active : t.active w floor) :
    firstActive w t.descriptor.seeIndex (patterns.map Pattern.clause) = none := by
  apply (first_none _).mpr
  intro c hc hit
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have higher : t.descriptor.seeIndex < p.descriptor.seeIndex := hit.1
  have other : p.active w floor :=
    ⟨Int.lt_trans active.1 higher, of_decide_eq_true hit.2⟩
  have same := rank_consistent ht hp (active_unique masks_separated ht hp active other)
  exact (Int.ne_of_lt higher) same

theorem standalone_retry {R : Type} (s : Snapshot (fun k : Key model => Entry k) R) :
    RetryWitnessed (decoder R) reentry s := by
  intro x k y j edge hx hy _ _
  obtain ⟨t, ht, active, eq⟩ := (partition.exactPath x _).mpr hx
  obtain ⟨hw, b, hb, hk, hf⟩ := edge
  have same := rank_consistent ht hb ((Option.some.inj eq).trans hk.symm)
  change firstActive y.word y.floor (patterns.map Pattern.clause) = some j at hy
  rw [← hw, hf, ← same, no_above ht active] at hy
  cases hy

end Sve

end
end IsaWitness.Std.RegistryV2
