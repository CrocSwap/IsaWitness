/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Coverage
public import IsaWitness.Std.Cycle.RegistryV2.Census
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {X K R : Type} {P : K → Type u} {s : Snapshot P R} {d : Decoder X K R}
variable {A : (k : K) → P k → Prop}

theorem classify (part : DecoderPartitionSound d) (cover : Coverage d s)
    (cert : Census s A) (x : X) :
    (d.source x none ∧ d.terminal x) ∨
    ∃ k, d.source x (some k) ∧
      ((∃ p, lookup s k = some p ∧ A k p) ∨
       (∃ r, s k = some (.excluded r) ∧ d.approved x k r)) := by
  cases h : d.select x with
  | none =>
    have src := (part.exactPath x none).mpr h
    exact .inl ⟨src, part.endPath x src⟩
  | some k =>
    refine .inr ⟨k, (part.exactPath x _).mpr h, ?_⟩
    rcases cover x k h with ⟨p, hp⟩ | hr
    · exact .inl ⟨p, hp, cert k p hp⟩
    · exact .inr hr

theorem witnessed (part : DecoderPartitionSound d) (cover : Coverage d s)
    (cert : Census s A) {x : X} {k : K} (src : d.source x (some k))
    (allowed : ∀ r, ¬ d.approved x k r) : ∃ p, lookup s k = some p ∧ A k p := by
  rcases cover x k ((part.exactPath x _).mp src) with ⟨p, hp⟩ | ⟨r, _, hr⟩
  · exact ⟨p, hp, cert k p hp⟩
  · exact False.elim (allowed r hr)

theorem Coverage.register [DecidableEq K] (cover : Coverage d s) (k : K) (p : P k) :
    Coverage d (put s k (.enabled p)) := by
  intro x j hj
  by_cases h : k = j
  · subst j
    exact .inl ⟨p, lookup_iff.mpr (put_here _ _ _)⟩
  · rw [lookup_elsewhere h, put_elsewhere h]
    exact cover x j hj

end
end IsaWitness.Std.RegistryV2
