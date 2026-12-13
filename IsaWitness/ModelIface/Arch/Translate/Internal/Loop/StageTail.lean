/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Loop.StageLoopBodies
meta import Lean
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

-- CORE: close the unique post-loop continuation of the kernel-checked frozen
-- source equation over its four inputs. Later proofs use the resulting definition.
meta section
open Lean Meta
namespace IsaWitness.Std.Translate.Loop.StageLoopBodies

omit hMF in
private def abstractTail (body : Expr) : List Expr → MetaM Expr
  | [] => pure body
  | input :: others => do
    let decl ← input.fvarId!.getDecl
    if decl.type.hasFVar then throwError "dependent stage-1 tail input"
    withLocalDeclD decl.userName decl.type fun fresh => do
      let abstracted ← abstractTail (body.replaceFVar input fresh) others
      mkLambdaFVars #[fresh] abstracted

omit hMF in
private partial def collectTail (term : Expr) : MetaM (Array Expr) := do
  unless term.getUsedConstants.contains ``ArmFull.Functions.AArch64_S1OutputMECID do return #[]
  match term with
  | .lam name type body bi =>
    withLocalDecl name bi type fun v => collectTail (body.instantiate1 v)
  | .letE name type value body _ =>
    let inValue ← collectTail value
    let inBody ← withLetDecl name type value fun v => collectTail (body.instantiate1 v)
    return inValue ++ inBody
  | .app _ _ =>
    let args := term.getAppArgs
    if term.getAppFn.isConstOf ``Bind.bind && args.size == 6 then
      let bound := args[4]!
      let next := args[5]!
      if bound.getAppFn.isConstOf ``ArmFull.sailUntilFuelM &&
          next.getUsedConstants.contains ``ArmFull.Functions.AArch64_S1OutputMECID then
        let context ← getLCtx
        let used := (collectFVars {} next).fvarSet
        let variables := context.foldl (init := #[]) fun xs decl =>
          if used.contains decl.fvarId then xs.push decl.toExpr else xs
        return #[← abstractTail next variables.toList]
    args.foldlM (init := #[]) fun xs arg => return xs ++ (← collectTail arg)
  | .mdata _ body | .proj _ _ body => collectTail body
  | _ => return #[]

run_meta
  let src ← getConstInfo ``s1_source
  let candidates ← forallTelescope src.type fun _ eq => collectTail eq.appArg!
  let #[value] := candidates | throwError "expected a unique stage-1 post-loop continuation"
  if value.hasFVar || value.hasMVar then throwError "stage-1 post-loop continuation was not closed"
  addDecl (.defnDecl {
    name := `IsaWitness.Std.Translate.Loop.StageLoopBodies.s1Tail
    levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe })
        (forceExpose := true)

end IsaWitness.Std.Translate.Loop.StageLoopBodies
end

