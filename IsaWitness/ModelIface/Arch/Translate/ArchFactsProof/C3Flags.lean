/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsUpd

/-!
# C3a: a hardware update is a flag update of the 8-aligned descriptor the walk read

Reuses the walk-structural proofs of `Translate.Proof.PropsWalk` (`translate_cases`,
`translate_ok_shape`,
`fAlts_update`, `walkFrom_leaf_read`, `leafUpdate_bits`) and the alignment lemmas of
`Translate.Proof.PropsUpd`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- **C3a.** -/
theorem walkUpdateIsFlags : WalkUpdateIsFlags := by
  intro c m acc va alt u hmem hupd
  rcases translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ | ⟨hc, r, level, a, d, t, hw⟩
  · rw [translate_noleaf c m acc va hc, List.mem_singleton] at hmem; subst hmem; cases hupd
  · rw [translate_walkErr c m acc va hc hw, List.mem_singleton] at hmem; subst hmem; cases hupd
  · obtain ⟨al, pf, idv, afw, dbw, -, -, -, hafw, hdbw, he⟩ := translate_ok_shape c m acc va hc hw
    have hlr := walkFrom_leaf_read c m va 4 _ _ _ level a d t (by rw [hw])
    rw [hw] at hlr
    have hal := walkFrom_leaf_aligned c m va 4 _ _ _ level a d t (tableBase0_aligned c) (by rw [hw])
    have hsrc : ∃ af db, alt.update = leafUpdate a d af db ∧ (af = true → c.ha = true) ∧
        (db = true → dbw = true) := by
      have hfa : ∀ k, alt ∈ fAlts level a d afw dbw k → ∃ af db, alt.update = leafUpdate a d af db ∧
          (af = true → c.ha = true) ∧ (db = true → dbw = true) := by
        intro k hk
        obtain ⟨af, db, h1, h2, h3⟩ := fAlts_update hk
        refine ⟨af, db, h1, fun e => ?_, h3⟩
        have := h2 e; rw [hafw] at this; simp only [Bool.and_eq_true] at this; exact this.1
      have hok : alt = okAltOf c acc va level a d dbw → ∃ af db, alt.update = leafUpdate a d af db ∧
          (af = true → c.ha = true) ∧ (db = true → dbw = true) := by
        intro e; subst e; exact ⟨c.ha, dbw, rfl, id, id⟩
      rw [he] at hmem
      simp only at hmem
      split at hmem
      · exact hfa _ hmem
      · split at hmem
        · rcases List.mem_append.1 hmem with h | h
          · exact hfa _ h
          · exact hok (List.mem_singleton.1 h)
        · split at hmem
          · exact hfa _ hmem
          · exact hok (List.mem_singleton.1 hmem)
    obtain ⟨af, db, hu, haf, hdb⟩ := hsrc
    rw [hupd] at hu
    obtain ⟨ha, ho, -, -, -⟩ := leafUpdate_bits hu.symm
    rw [he]
    refine ⟨by rw [ha]; exact hal, by rw [ha]; exact hlr.1, by rw [ho, ha]; exact hlr.2, af, db,
        haf,
      fun e => ?_, by rw [ha, ho]; exact hu.symm⟩
    have := hdb e
    rw [hdbw] at this
    simp only [Bool.and_eq_true] at this
    exact ⟨this.2, by rw [ho]; exact this.1⟩

end IsaWitness.Std.ArchFacts
