/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import Lean
public meta import Lean
public import IsaWitness.ModelIface.Core.Tools.Log

public section
noncomputable section
meta section
-- CORE: Generic bounded proof search for proposition structures using projections of existing facts and constructor applications; every result is kernel checked, with no model-specific rules.
open Lean Meta Elab Tactic
namespace IsaWitness.Std.Kit.Pilot.StructuredFacts
private partial def projections (proof : Expr) (fuel : Nat) : MetaM (Array Expr) := do
  let mut out := #[proof]
  if fuel == 0 then return out
  let ty ← withTransparency .default (whnf (← inferType proof))
  if ty.isAppOfArity ``And 2 then
    let left ← mkAppM ``And.left #[proof]
    let right ← mkAppM ``And.right #[proof]
    return out ++ (← projections left (fuel-1)) ++ (← projections right (fuel-1))
  let .const name _ := ty.getAppFn | return out
  unless (getStructureInfo? (← getEnv) name).isSome do return out
  let .inductInfo info ← getConstInfo name | return out
  let [ctor] := info.ctors | return out
  let .ctorInfo ci ← getConstInfo ctor | return out
  for idx in [:ci.numFields] do
    try
      let field := mkProj name idx proof
      if ← isProp (← inferType field) then
        out := out ++ (← projections field (fuel-1))
    catch _ => pure ()
  return out
private partial def construct (target : Expr) (facts : Array Expr)
    (atomic : Expr → MetaM (Option Expr)) (fuel : Nat) : MetaM (Option Expr) := do
  for fact in facts do
    let saved ← saveState
    if ← isDefEq target (← inferType fact) then return some fact
    saved.restore
  if let some pf ← atomic target then return some pf
  if fuel == 0 then return none
  let ty ← withTransparency .default (whnf target)
  let .const name levels := ty.getAppFn | return none
  unless (getStructureInfo? (← getEnv) name).isSome do return none
  let .inductInfo info ← getConstInfo name | return none
  let [ctor] := info.ctors | return none
  let saved ← saveState
  try
    let value := mkConst ctor levels
    let (args, _, result) ← forallMetaTelescopeReducing (← inferType value)
    unless ← isDefEq result target do saved.restore; return none
    for arg in args do
      if ← arg.mvarId!.isAssigned then continue
      let fieldType ← instantiateMVars (← inferType arg)
      unless ← isProp fieldType do saved.restore; return none
      let some pf ← construct fieldType facts atomic (fuel-1)
        | do
          pure ()
          let path : System.FilePath := "logs/structured-fail.txt"
          let size ← if ← path.pathExists then pure (← path.metadata).byteSize else pure 0
          if size < 12000 then
            let message := s!"depth={fuel} field: {← ppExpr fieldType}"
            IsaWitness.Std.Kit.Pilot.Log.append path fun out => out.putStrLn message
          saved.restore
          return none
      arg.mvarId!.assign pf
    let proof ← instantiateMVars (mkAppN value args)
    if proof.hasMVar then saved.restore; return none
    unless ← isDefEq (← inferType proof) target do saved.restore; return none
    return some proof
  catch _ => saved.restore; return none
/-- Only existing proof projections, bounded structure constructors, and the caller's checked atomic solver are used. -/
def gather (extra : Array Expr := #[]) : MetaM (Array Expr) := do
  let mut facts := #[]
  for localDecl in (← getLCtx) do
    if localDecl.isImplementationDetail then continue
    if ← isProp localDecl.type then
      facts := facts ++ (← projections (mkFVar localDecl.fvarId) 5)
    if facts.size > 2048 then return #[]
  for proof in extra do
    facts := facts ++ (← projections proof 5)
    if facts.size > 4096 then return #[]
  return facts

def synthesize (target : Expr) (atomic : Expr → MetaM (Option Expr)) (extra : Array Expr := #[]) : MetaM (Option Expr) := do
  if (← instantiateMVars target).hasExprMVar then return none
  construct target (← gather extra) atomic 8
elab "structured_fact" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some proof ← synthesize (← goal.getType) (fun _ => pure none)
      | throwError "no structured proof from existing typed facts"
    goal.assign proof
    replaceMainGoal []
end IsaWitness.Std.Kit.Pilot.StructuredFacts

end
