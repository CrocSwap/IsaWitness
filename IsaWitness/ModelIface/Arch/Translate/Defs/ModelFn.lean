/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Lean

public section
namespace IsaWitness.Std.Translate.Proof

/-- Is this a model function (one `det_tac` may cache or inline)? -/
meta def isModelFn (e : Lean.Expr) : Bool :=
  match e.getAppFn.constName? with
  | some n => n.getPrefix == `ArmFull.Functions || n.getPrefix == `ArmFull
  | none => false

/-- The last name component of an expression's head constant. -/
meta def headLast (e : Lean.Expr) : String :=
  match e.getAppFn.constName? with
  | some (.str _ last) => last
  | _ => ""

end IsaWitness.Std.Translate.Proof
