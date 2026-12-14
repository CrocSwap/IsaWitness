/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.SveV1.Separation

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Exact characterization, independent of old exclusions, at entry and on retry. -/
theorem selectIff {w : BitVec 32} {floor : Option Int} {k : DeltaKey} :
    select w floor = some (.extra k) ↔
      w &&& k.desc.mask = k.desc.value ∧ floor.getD (-1) < k.desc.see := by
  constructor
  · intro h
    cases old : legacy w floor with
    | some f => simp [select, old] at h
    | none =>
      have q : deltaOrder.find? (active w floor) = some k := by
        simpa [select, old] using h
      exact activeHit (List.find?_some q)
  · rintro ⟨hit, lt⟩
    have h : active w floor k = true := by simp [active, hit, lt]
    rw [select, legacyMiss hit, firstActive h]
    rfl

theorem entryIff {w : BitVec 32} {k : DeltaKey} :
    select w none = some (.extra k) ↔ w &&& k.desc.mask = k.desc.value := by
  have pos : (-1 : Int) < k.desc.see := by cases k <;> decide
  exact selectIff.trans ⟨And.left, fun hit => ⟨hit, pos⟩⟩

/-- Every new key has a concrete source word at entry. -/
theorem origin (k : DeltaKey) : select k.desc.value none = some (.extra k) := by
  apply entryIff.mpr
  cases k <;> decide

theorem legacyIff {w : BitVec 32} {floor : Option Int} {f : Form} :
    select w floor = some (.legacy f) ↔ legacy w floor = some f := by
  cases h : legacy w floor with
  | some g => simp [select, h]
  | none => cases d : deltaOrder.find? (active w floor) <;> simp [select, h, d]

theorem missIff {w : BitVec 32} {floor : Option Int} :
    select w floor = none ↔
      legacy w floor = none ∧ ∀ k, active w floor k ≠ true := by
  constructor
  · intro h
    constructor
    · cases q : legacy w floor with
      | none => rfl
      | some f => simp [select, q] at h
    · intro k hk
      have found := selectIff.mpr (activeHit hk)
      rw [h] at found
      contradiction
  · rintro ⟨q, absent⟩
    have miss : deltaOrder.find? (active w floor) = none :=
      List.find?_eq_none.mpr fun k _ => absent k
    rw [select, q, miss]
    rfl

/-- Legacy origins cannot re-enter through the delta. This also preserves failed retries. -/
theorem legacyRetry {w : BitVec 32} {f : Form} (h : classifyForm w = some f)
    (floor : Option Int) : select w floor = (legacy w floor).map Key.legacy := by
  have entry : legacy w none = some f := h
  have absent : ∀ k, active w floor k ≠ true := by
    intro k hk
    rw [legacyMiss (activeHit hk).1] at entry
    contradiction
  cases old : legacy w floor with
  | some g => exact legacyIff.mpr old
  | none => exact missIff.mpr ⟨old, absent⟩

/-- The new patterns have no lower-priority successor after their SEE index. -/
theorem exhausted {w : BitVec 32} {k : DeltaKey} (h : select w none = some (.extra k))
    {i : Int} (hi : k.desc.see ≤ i) : select w (some i) = none := by
  have hit := entryIff.mp h
  apply missIff.mpr
  refine ⟨legacyMiss hit _, ?_⟩
  intro j hj
  obtain ⟨mask, below⟩ := activeHit hj
  have same := hitUnique hit mask
  subst j
  exact (Int.not_lt_of_ge hi) below

theorem retryExtra {w : BitVec 32} {k : DeltaKey} (h : select w none = some (.extra k)) :
    retry w (.extra k) = none :=
  exhausted h (Int.le_refl _)

end IsaWitness.Std.SveV1
