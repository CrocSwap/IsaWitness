"""Generate stdlib/IsaWitness/Std/Cycle/Proof/S7Complete.lean from witnesses.json (argv[1]).

Run from stdlib/. The module proves the signed (B') `s7_classify_complete` and its satisfiability
witness, using a private total inventory of the 785 witnessed forms (FSQRT excluded).
"""
import json
import sys

data = json.load(open(sys.argv[1]))
rows = data["rows"]
assert len(rows) == 785, len(rows)
assert [m["ctor"] for m in data["missing"]] == ["fsqrt_float_aarch64_instrs_float_arithmetic_unary"]
modules = sorted(set(r["module"] for r in rows))

imports = "\n".join(f"import {m}" for m in modules)
arms = "\n".join(f"  | .«{r['ctor']}» => some {r['witness']}" for r in rows)

out = f'''/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.AllForms
public import IsaWitness.Std.Forms.AddSubImm.Bundle
{imports}

/-!
# S7b: classification is complete (signed amendment B')

Every encoding of a witnessed inventory form classifies, provided the inventory holds a witness for
every form outside `Std.Cycle.excludedForms` and the encoding avoids the form's reserved cubes.
`classifyForm` returns the first matching form `g`: either `f` itself, or the earlier form of one of
the genuinely overlapping pairs (listed in `__DecodeA64` order). FSQRT, the one excluded form,
overlaps no other form, so it is the first match only for its own encodings.

The satisfiability witness uses `fullInventory`, generated from `forms.tsv`: every form's proved
`FormWitness`, and `none` for FSQRT.
-/

open IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private def fsqrtForm : Form := .«fsqrt_float_aarch64_instrs_float_arithmetic_unary»

private def isFsqrt : Form → Bool
  | .«fsqrt_float_aarch64_instrs_float_arithmetic_unary» => true
  | _ => false

private theorem eq_fsqrt_of_isFsqrt {{f : Form}} (h : isFsqrt f = true) : f = fsqrtForm := by
  cases f <;> first | rfl | cases h

/-- Every form is listed in `allForms`. -/
private theorem allForms_mem (f : Form) : f ∈ allForms := by
  cases f <;> simp [allForms]

/-- FSQRT is pattern-disjoint from every other inventory form. -/
private theorem fsqrt_disjoint_all :
    allForms.all (fun g => isFsqrt g || formsDisjoint fsqrtForm g) = true := by
  decide

private theorem matchesForm_iff (f : Form) (w : BitVec 32) :
    matchesForm f w = true ↔ (w &&& f.mask = f.value ∧ ∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) := by
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq]

public section

/-- **S7b (`classify_complete`, signed amendment B').** Every encoding of a witnessed inventory
form that avoids the form's reserved cubes classifies, under an inventory that witnesses every form
outside `Std.Cycle.excludedForms`. -/
theorem s7_classify_complete (inv : InventoryWitnesses)
    (f : Form) (W : FormWitness f) (hinv : inv f = some W) (x : W.spec.Fields)
    (htot : ∀ g, g ∉ Std.Cycle.excludedForms → (inv g).isSome)
    (hres : ∀ c ∈ f.reserved, W.spec.encode x &&& c.1 ≠ c.2) :
    ∃ d : DecodedForm inv, classify inv (W.spec.encode x) = some d := by
  have hmf : matchesForm f (W.spec.encode x) = true :=
    (matchesForm_iff f _).2 ⟨W.spec.encode_mask x, hres⟩
  have hfind : classifyForm (W.spec.encode x) = allForms.find? (fun g => matchesForm g (W.spec.encode x)) := rfl
  cases hF : allForms.find? (fun g => matchesForm g (W.spec.encode x)) with
  | none =>
    have := List.find?_eq_none.mp hF f (allForms_mem f)
    rw [hmf] at this
    exact absurd rfl this
  | some g =>
    have hmg0 := List.find?_some hF
    have hmg : matchesForm g (W.spec.encode x) = true := hmg0
    have hgm := (matchesForm_iff g _).1 hmg
    obtain ⟨Wg, hWg⟩ : ∃ Wg, inv g = some Wg := by
      by_cases hex : g ∈ Std.Cycle.excludedForms
      · have hg : g = fsqrtForm := by
          simpa [Std.Cycle.excludedForms, fsqrtForm] using hex
        have hdis := List.all_eq_true.mp fsqrt_disjoint_all f (allForms_mem f)
        simp only [Bool.or_eq_true] at hdis
        rcases hdis with hfs | hdisj
        · have hf := eq_fsqrt_of_isFsqrt hfs
          subst hg
          subst hf
          exact ⟨W, hinv⟩
        · subst hg
          exact absurd ⟨hmg, hmf⟩ (formsDisjoint_sound hdisj (W.spec.encode x))
      · exact Option.isSome_iff_exists.mp (htot g hex)
    refine ⟨⟨g, Wg, hWg, Classical.choose (Wg.spec.encode_onto _ hgm.1 hgm.2)⟩, ?_⟩
    unfold classify
    rw [hfind, hF]
    dsimp only
    split
    · rename_i hnone
      rw [hWg] at hnone
      cases hnone
    · rename_i W' hW'
      have hWeq : W' = Wg := Option.some.inj (hW'.symm.trans hWg)
      subst hWeq
      split
      · rfl
      · rename_i hneg
        exact absurd hgm hneg

end

/-- The full inventory: every form's proved witness (generated from `forms.tsv`), and no witness
for the excluded FSQRT form. Public (not exposed), so signed statements can name this one table. -/
public noncomputable def fullInventory : InventoryWitnesses := fun f =>
  match f with
{arms}
  | .«fsqrt_float_aarch64_instrs_float_arithmetic_unary» => none

private theorem fullInventory_total :
    ∀ g, g ∉ Std.Cycle.excludedForms → (fullInventory g).isSome := by
  intro g hg
  cases g <;> first
    | rfl
    | exact absurd (by simp [Std.Cycle.excludedForms]) hg

public section

/-- Satisfiability of the full hypothesis set of `s7_classify_complete`: the full inventory, the
ADD (immediate) form with its witness, its generated witness word's fields, and no reserved cubes. -/
theorem s7_classify_complete_sat :
    ∃ (inv : InventoryWitnesses) (f : Form) (W : FormWitness f) (_ : inv f = some W)
      (x : W.spec.Fields),
      (∀ g, g ∉ Std.Cycle.excludedForms → (inv g).isSome) ∧
      (∀ c ∈ f.reserved, W.spec.encode x &&& c.1 ≠ c.2) := by
  obtain ⟨x⟩ := Forms.AddSubImm.Add.witness.spec.fields_nonempty
  exact ⟨fullInventory, Forms.AddSubImm.Add.form, Forms.AddSubImm.Add.witness, rfl, x,
    fullInventory_total, fun c hc => by simp [Form.reserved] at hc⟩

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨inv, f, W, hinv, x, htot, hres⟩ := s7_classify_complete_sat
  have _ := s7_classify_complete inv f W hinv x htot hres
  trivial

end

#print axioms s7_classify_complete
#print axioms s7_classify_complete_sat

end IsaWitness.Std.Cycle.Proof
'''
open("IsaWitness/Std/Cycle/Proof/S7Complete.lean", "w").write(out)
print("wrote", len(out.splitlines()), "lines;", len(modules), "imports")
