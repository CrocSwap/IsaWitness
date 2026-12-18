/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Run
/-!
# `Release.TwoRun.CalleeSummary.DecRef.ExampleOk`: the instance meets `Ent.Ok` and `Ent.RetOk`

Each of `Ok`'s fields is evaluated at the instance; none is exempt: the guards, the alignment
and range facts, both code images clear of the seven stores, and every load's `Reads`. The
latter include the frame reloads at steps 41-44 against the stores at steps 0-3.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
set_option autoImplicit false

private theorem outside (p : BitVec 64) (n : Nat) (bound : p.toNat + n ≤ 2^64)
    (apart : ∀ r ∈ e.stores, r.1.toNat + r.2 ≤ 2^64 ∧
      (r.1.toNat + r.2 ≤ p.toNat ∨ p.toNat + n ≤ r.1.toNat))
    (i : Nat) (hi : i < n) : ¬ e.foot (p + BitVec.ofNat 64 i) := by
  rintro ⟨r, hr, j, hj, eq⟩
  obtain ⟨h, ha⟩ := apart r hr
  have z := congrArg BitVec.toNat eq
  rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at z
  omega


theorem ret : e.RetOk := by
  refine ⟨by decide +kernel, by decide +kernel, outside _ _ (by decide +kernel) ?_⟩
  intro r hr
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem ok : e.Ok where
  rc1 := by decide +kernel
  tag := by decide +kernel
  noObjs := by decide +kernel
  pgNz := by decide +kernel
  owner := by decide +kernel
  used2 := by decide +kernel
  bAl := by decide +kernel
  bLo := by decide +kernel
  spAl := by decide +kernel
  spLo := by decide +kernel
  aAl := by decide +kernel
  aLo := by decide +kernel
  pgAl := by decide +kernel
  pgLo := by decide +kernel
  l1Al := by decide +kernel
  l1Lo := by decide +kernel
  l2Al := by decide +kernel
  l2Lo := by decide +kernel
  codeDec := by
    apply outside _ _ (by decide +kernel)
    intro r hr
    simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  codeMf := by
    apply outside _ _ (by decide +kernel)
    intro r hr
    simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  rcR := by unfold Ent.Reads; decide +kernel
  hiR := by unfold Ent.Reads; decide +kernel
  mapR := by unfold Ent.Reads; decide +kernel
  l1R := by unfold Ent.Reads; decide +kernel
  l2R := by unfold Ent.Reads; decide +kernel
  ownR := by unfold Ent.Reads; decide +kernel
  headR := by unfold Ent.Reads; decide +kernel
  usedR := by unfold Ent.Reads; decide +kernel
  r20 := by unfold Ent.Reads; decide +kernel
  r19 := by unfold Ent.Reads; decide +kernel
  r22 := by unfold Ent.Reads; decide +kernel
  r21 := by unfold Ent.Reads; decide +kernel
  r24 := by unfold Ent.Reads; decide +kernel
  r23 := by unfold Ent.Reads; decide +kernel
  fp := by unfold Ent.Reads; decide +kernel
  lr := by unfold Ent.Reads; decide +kernel

/-- Every heap byte of the instance is a low VA. -/
theorem lowW : LowVAs (bytesOf' geom) := by
  intro x hx
  apply IsaWitness.Release.Export.KitMem.Untagged.of_lt
  rcases hx with ⟨c, hc, hr⟩ | ⟨p, hp, hr | ⟨b, hb, hr⟩⟩ | ⟨r, hr', hr⟩
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
