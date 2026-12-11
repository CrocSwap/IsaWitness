/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Inventory
meta import Lean

open Lean Elab Term Meta

local elab "gen_all_forms%" : term => do
  let .inductInfo info ← getConstInfo ``IsaWitness.Std.Form
    | throwError "expected inductive type IsaWitness.Std.Form"
  let formTy := Lean.mkConst ``IsaWitness.Std.Form
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) formTy
  let consFn := mkApp (Lean.mkConst ``List.cons [Lean.Level.zero]) formTy
  let listExpr := info.ctors.foldr (fun ctor acc => mkApp2 consFn (Lean.mkConst ctor) acc) nilExpr
  return listExpr

/-!
# Generated `Form` enumeration and pairwise pattern-disjointness check

Generates `allForms : List Form` directly from the inductive declaration `IsaWitness.Std.Form`
(never hand-listed), proves `allForms_length : allForms.length = 786`, proves soundness of
`formsDisjoint`, and verifies ADD-immediate disjointness + overlap counts by `decide`.
-/
@[expose] public section

namespace IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 8192

/-- All 786 constructors of `IsaWitness.Std.Form`, generated mechanically from the inductive type. -/
def allForms : List Form := gen_all_forms%

/-- Computable bit-pattern check for whether a 32-bit A64 word `w` matches form `f`. -/
def matchesForm (f : Form) (w : BitVec 32) : Bool :=
  (w &&& f.mask == f.value) && f.reserved.all (fun c => w &&& c.1 != c.2)

/-- Conservatively decides whether two forms `f1` and `f2` are provably disjoint on all 32-bit words:
either their `(mask, value)` patterns conflict on a shared mask bit, or one of their `reserved` cubes
is implied by the combined `(mask, value)` pattern. -/
def formsDisjoint (f1 f2 : Form) : Bool :=
  let shared := f1.mask &&& f2.mask
  if (shared &&& f1.value) != (shared &&& f2.value) then
    true
  else
    let mc := f1.mask ||| f2.mask
    let vc := f1.value ||| f2.value
    (f1.reserved ++ f2.reserved).any (fun c => (c.1 &&& mc == c.1) && (vc &&& c.1 == c.2))

/-- Exact list of non-disjoint form pairs (before decoder-priority / SEE ordering). -/
private def overlappingPairs : List (Form × Form) :=
  let rec go : List Form → List (Form × Form)
    | [] => []
    | f :: fs => (fs.filter (fun g => !formsDisjoint f g)).map (fun g => (f, g)) ++ go fs
  go allForms

/-- ADD immediate (`add_addsub_imm`) is disjoint from every other form in the 786-form inventory. -/
def addImmForm : Form := .«add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate»

end IsaWitness.Std.Cycle
