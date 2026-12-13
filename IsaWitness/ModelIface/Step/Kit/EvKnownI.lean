/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public meta import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs

/-! `ev_known_i pfx`: `ev_known` for generated lemmas that carry leading instance binders (Step
modules declare `variable [StepFacts]`, so every `pfx.f` starts with that instance). The binders
beyond `f`'s arguments are synthesized; the rest take `f`'s arguments in order. -/

public section

namespace IsaWitness.Std.Kit.Closure

open Lean Elab Tactic Meta in
/-- Close a call `f args` with the generated lemma `pfx.f`, synthesizing its leading instances. -/
elab "ev_known_i " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let lem := pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let c ← mkConstWithFreshMVarLevels lem
  let (mvs, _, _) ← forallMetaTelescope (← inferType c)
  let args := p.getAppArgs
  unless args.size ≤ mvs.size do throwError "lemma arity too small for {n}"
  let k := mvs.size - args.size
  for i in [0:args.size] do
    unless ← isDefEq mvs[k + i]! args[i]! do throwError "argument mismatch for {n}"
  for i in [0:k] do
    let inst ← synthInstance (← instantiateMVars (← inferType mvs[i]!))
    unless ← isDefEq mvs[i]! inst do throwError "instance mismatch for {n}"
  let pf ← instantiateMVars (mkAppN c mvs)
  unless ← isDefEq (← inferType pf) t do throwError "lemma type mismatch for {n}"
  g.assign pf
  replaceMainGoal []

end IsaWitness.Std.Kit.Closure
