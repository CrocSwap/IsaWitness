/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.AuxLemma

open Lean Meta Elab Tactic
namespace IsaWitness.Base.Tools

/-- Like `decide +kernel` for a monomorphic goal with independent local inputs.
Abstract the inputs before kernel checking. The decision must reduce to true even
with the inputs left arbitrary. For example, the walk can inspect the page tables
but cannot rely on the contents of a variable data page. -/
elab "input_decide" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let pf ← mkDecideProof ty
  let xs := ((← getLCtx).getFVarIds.filter fun x => ty.containsFVar x).map mkFVar
  for x in xs do
    if (← x.fvarId!.getDecl).isLet then
      throwError "input_decide expects ordinary variables"
  let prop ← mkForallFVars xs ty
  let term ← mkLambdaFVars xs pf
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] prop term
  g.assign (mkAppN (mkConst name) xs)
  replaceMainGoal []

end IsaWitness.Base.Tools
