/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ExampleRel
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Return
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Entry Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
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
  refine ⟨by decide, by decide, outside _ _ (by decide) ?_⟩
  intro r hr
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem ok : e.Ok where
  warm := by decide +kernel
  spAl := by decide +kernel
  spLo := by decide +kernel
  tlsAl := by decide +kernel
  tlsLo := by decide +kernel
  slotAl := by decide +kernel
  slotLo := by decide +kernel
  pgAl := by decide +kernel
  pgLo := by decide +kernel
  baseAl := by decide +kernel
  baseLo := by decide +kernel
  code := by
    apply outside _ _ (by decide)
    intro r hr
    simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  pairLo := by unfold Ent.Reads; decide +kernel
  pairHi := by unfold Ent.Reads; decide +kernel
  page := by unfold Ent.Reads; decide +kernel
  head := by unfold Ent.Reads; decide +kernel
  link := by unfold Ent.Reads; decide +kernel
  count := by unfold Ent.Reads; decide +kernel
  saved := by unfold Ent.Reads; decide +kernel
  fp := by unfold Ent.Reads; decide +kernel
  lr := by unfold Ent.Reads; decide +kernel
  hb := by unfold IsaWitness.Release.Export.KitPie.Aligned; decide +kernel
  hl := by unfold IsaWitness.Release.Export.KitPie.LowImage; decide +kernel

theorem lowW : LowVAs (bytesOf' geom) := by
  intro x hx
  apply IsaWitness.Release.Export.KitMem.Untagged.of_lt
  rcases hx with ⟨c, hc, hr⟩ | ⟨p, hp, hr | ⟨b, hb, hr⟩⟩ | ⟨r, hr', hr⟩
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)
  · simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> exact Nat.lt_of_lt_of_le hr.2 (by decide)


end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
