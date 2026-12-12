/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.OutcomeDefs

/-!
# Decidable `classifyFormAbove` on a cube

For the words of a cube (`w &&& M = V`), `aboveCert k M V allForms` scans `allForms` once. A form at or below `k` is
skipped. So is a form whose pattern is disjoint from the cube, or one of whose reserved cubes contains it. A form whose pattern contains the cube, with every
reserved cube disjoint from it, is the answer. Any other form leaves the certificate undetermined (`none`).
`classifyFormAbove_of_cert` is its soundness, so `classifyFormAbove k w` is computed by `decide` over the cube.
-/

open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof.SeeAboveCert
set_option autoImplicit false

public section

/-- The cube `M`/`V` and the pattern `m`/`v` disagree on a bit both fix. -/
@[expose] def disjointCube (M V m v : BitVec 32) : Bool := M &&& m &&& (V ^^^ v) != 0#32

/-- The pattern `m`/`v` contains the cube `M`/`V`. -/
@[expose] def insideCube (M V m v : BitVec 32) : Bool := (m &&& ~~~M == 0#32) && (V &&& m == v)

/-- Per-form verdict: `some false` skip, `some true` the answer, `none` undetermined. -/
@[expose] def verdict (k : Int) (M V : BitVec 32) (f : Form) : Option Bool :=
  if !decide (k < f.seeIndex) then some false
  else if disjointCube M V f.mask f.value then some false
  else if f.reserved.any (fun c => insideCube M V c.1 c.2) then some false
  else if insideCube M V f.mask f.value && f.reserved.all (fun c => disjointCube M V c.1 c.2) then some true
  else none

/-- The certificate: `some r` when the scan settles on `r`. -/
@[expose] def aboveCert (k : Int) (M V : BitVec 32) : List Form → Option (Option Form)
  | [] => some none
  | f :: fs =>
    match verdict k M V f with
    | some false => aboveCert k M V fs
    | some true => some (some f)
    | none => none

theorem and_ne_of_disjoint {w M V m v : BitVec 32} (cube : w &&& M = V) (h : disjointCube M V m v = true) :
    (w &&& m == v) = false := by
  simp only [disjointCube, bne_iff_ne, ne_eq] at h
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro hm
  apply h
  subst cube hm
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
  cases w.getLsbD i <;> cases M.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem and_eq_of_inside {w M V m v : BitVec 32} (cube : w &&& M = V) (h : insideCube M V m v = true) :
    (w &&& m == v) = true := by
  simp only [insideCube, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hm, hv⟩ := h
  simp only [beq_iff_eq]
  rw [← hv, ← cube]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun x : BitVec 32 => x.getLsbD i) hm
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hb ⊢
  revert hb
  cases w.getLsbD i <;> cases M.getLsbD i <;> cases m.getLsbD i <;> simp

theorem matches_false_of_verdict {k : Int} {w M V : BitVec 32} {f : Form} (cube : w &&& M = V)
    (h : verdict k M V f = some false) : (decide (k < f.seeIndex) && matchesForm f w) = false := by
  unfold verdict at h
  by_cases hk : k < f.seeIndex
  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hd : disjointCube M V f.mask f.value = true
    · simp only [matchesForm, and_ne_of_disjoint cube hd, Bool.false_and, Bool.and_false]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr : f.reserved.any (fun c => insideCube M V c.1 c.2) = true
      · obtain ⟨c, hc, hin⟩ := List.any_eq_true.mp hr
        have hres : f.reserved.all (fun c => w &&& c.1 != c.2) = false := by
          apply List.all_eq_false.mpr
          refine ⟨c, hc, ?_⟩
          simp only [bne, and_eq_of_inside cube hin, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        simp only [matchesForm, hres, Bool.and_false]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> cases h
  · simp [hk]

theorem matches_true_of_verdict {k : Int} {w M V : BitVec 32} {f : Form} (cube : w &&& M = V)
    (h : verdict k M V f = some true) : (decide (k < f.seeIndex) && matchesForm f w) = true := by
  unfold verdict at h
  by_cases hk : k < f.seeIndex
  · simp only [hk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hd : disjointCube M V f.mask f.value = true
    · simp only [hd, ↓reduceIte] at h; cases h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hr : f.reserved.any (fun c => insideCube M V c.1 c.2) = true
      · simp only [hr, ↓reduceIte] at h; cases h
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hin
          simp only [Bool.and_eq_true, List.all_eq_true] at hin
          obtain ⟨hin, hres⟩ := hin
          simp only [hk, decide_true, Bool.true_and, matchesForm, and_eq_of_inside cube hin, List.all_eq_true]
          intro c hc
          have := and_ne_of_disjoint cube (hres c hc)
          simpa [bne, Bool.not_eq_true'] using this
        · cases h
  · simp [hk] at h

/-- **Soundness of `aboveCert`.** -/
theorem find_of_aboveCert {k : Int} {w M V : BitVec 32} (cube : w &&& M = V) :
    ∀ (fs : List Form) (r : Option Form), aboveCert k M V fs = some r →
      fs.find? (fun f => decide (k < f.seeIndex) && matchesForm f w) = r := by
  intro fs
  induction fs with
  | nil => intro r h; simp only [aboveCert, Option.some.injEq] at h; subst h; rfl
  | cons f fs ih =>
    intro r h
    unfold aboveCert at h
    cases hv : verdict k M V f with
    | none => rw [hv] at h; cases h
    | some b =>
      cases b with
      | false =>
        rw [hv] at h
        rw [List.find?_cons, matches_false_of_verdict cube hv]
        exact ih r h
      | true =>
        rw [hv] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [List.find?_cons, matches_true_of_verdict cube hv]

theorem classifyFormAbove_of_cert {k : Int} {w M V : BitVec 32} {r : Option Form} (cube : w &&& M = V)
    (h : aboveCert k M V allForms = some r) : classifyFormAbove k w = r := by
  unfold classifyFormAbove
  exact find_of_aboveCert cube allForms r h

/-- The certificate settles on "no form above `k`". -/
@[expose] def certNone (k : Int) (M V : BitVec 32) : Bool :=
  match aboveCert k M V allForms with
  | some none => true
  | _ => false

/-- The certificate settles on a form with `SEE` index `idx` whose floor (if any) is at most `k`. -/
@[expose] def certTarget (k : Int) (M V : BitVec 32) (idx : Int) : Bool :=
  match aboveCert k M V allForms with
  | some (some g) => g.seeIndex == idx && g.seeFloor.all (fun fl => decide (fl ≤ k))
  | _ => false

theorem classifyFormAbove_none_of_cert {k : Int} {w M V : BitVec 32} (cube : w &&& M = V)
    (h : certNone k M V = true) : classifyFormAbove k w = none := by
  unfold certNone at h
  split at h
  · rename_i hc; exact classifyFormAbove_of_cert cube hc
  · cases h

theorem classifyFormAbove_target_of_cert {k : Int} {w M V : BitVec 32} {idx : Int} (cube : w &&& M = V)
    (h : certTarget k M V idx = true) :
    ∃ g, classifyFormAbove k w = some g ∧ g.seeIndex = idx ∧ ∀ fl, g.seeFloor = some fl → fl ≤ k := by
  unfold certTarget at h
  split at h
  · rename_i g hc
    simp only [Bool.and_eq_true, beq_iff_eq, Option.all_eq_true, decide_eq_true_eq] at h
    exact ⟨g, classifyFormAbove_of_cert cube hc, h.1, fun fl hfl => h.2 fl hfl⟩
  · cases h

end

end IsaWitness.Std.Cycle.Proof.SeeAboveCert
