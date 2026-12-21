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

end IsaWitness.Std.Translate.Proof
