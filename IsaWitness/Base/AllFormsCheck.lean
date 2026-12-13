/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
/-
l4-fidelity (C7/review #7, launch-1 06:58Z): the literal `allForms` of Base.Interface.Classify is
the constructor list of `Form`, in declaration order. Private to Base (no namespace imports it).
-/
module
import IsaWitness.Base.Interface.Classify
public meta import Lean

open Lean Elab Term Meta

local elab "gen_all_forms%" : term => do
  let .inductInfo info ← getConstInfo ``IsaWitness.Std.Form
    | throwError "expected inductive type IsaWitness.Std.Form"
  let formTy := Lean.mkConst ``IsaWitness.Std.Form
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) formTy
  let consFn := mkApp (Lean.mkConst ``List.cons [Lean.Level.zero]) formTy
  let listExpr := info.ctors.foldr (fun ctor acc => mkApp2 consFn (Lean.mkConst ctor) acc) nilExpr
  return listExpr

namespace IsaWitness.Std.Cycle
set_option maxRecDepth 8192

/-- The generated literal `allForms` is exactly the signed `gen_all_forms%` value. -/
theorem allForms_eq_ctors : allForms = gen_all_forms% := rfl

end IsaWitness.Std.Cycle
