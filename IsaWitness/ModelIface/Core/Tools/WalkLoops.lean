/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: privileged source reflection factors actual frozen walk loop lambdas into public
-- definitions. Kernel-checked definitional equations link every replacement to the original model
-- source.
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public meta import Lean
public section
meta section
open Lean Meta Elab Command
namespace IsaWitness.Std.Kit.Tools.WalkLoops
syntax (name := exposeWalkLoops) "expose_walk_loops " ident " as " ident : command
private def loopName : Name := ``ArmFull.sailUntilFuelM
private def capture (value : Expr) : MetaM (Expr × Array Expr) := do
  let context ← getLCtx
  let mut used := (collectFVars {} value).fvarSet
  used := (collectFVars {fvarSet := used} (← inferType value)).fvarSet
  let mut changed := true
  while changed do
    changed := false
    for decl in context do
      if used.contains decl.fvarId then
        for item in (collectFVars {} decl.type).fvarSet.toList do
          unless used.contains item do used := used.insert item; changed := true
        if let some body := decl.value? then
          for item in (collectFVars {} body).fvarSet.toList do
            unless used.contains item do used := used.insert item; changed := true
  let variables := context.foldl (init := #[]) fun xs decl =>
    if used.contains decl.fvarId then xs.push decl.toExpr else xs
  let arguments := context.foldl (init := #[]) fun xs decl =>
    if used.contains decl.fvarId && !decl.isLet then xs.push decl.toExpr else xs
  let closed ← mkLambdaFVars variables value (generalizeNondepLet := false)
  if closed.hasFVar || closed.hasMVar then throwError "source-loop closure is not closed"
  return (closed, arguments)
private def publish (name : Name) (value : Expr) : MetaM Expr := do
  let (closed,arguments) ← capture value
  let type ← inferType closed
  addDecl (.defnDecl
      {name,levelParams := [],type,value := closed,hints := .abbrev,
        safety := .safe}) (forceExpose := true)
  logInfo m!"source loop export {name}: {type}"
  return mkAppN (mkConst name) arguments
private partial def factor (stem : Name) (arity : Nat) (count : IO.Ref Nat) (term : Expr) : MetaM
                  Expr := do
  unless term.getUsedConstants.contains loopName do return term
  match term with
  | .lam name type body bi =>
    withLocalDecl name bi type fun item => do
      let body ← factor stem arity count (body.instantiate1 item)
      mkLambdaFVars #[item] body
  | .forallE name type body bi =>
    withLocalDecl name bi type fun item => do
      let body ← factor stem arity count (body.instantiate1 item)
      mkForallFVars #[item] body
  | .letE name type value body _ =>
    let value ← factor stem arity count value
    withLetDecl name type value fun item => do
      let body ← factor stem arity count (body.instantiate1 item)
      mkLetFVars #[item] body (generalizeNondepLet := false)
  | .app function argument =>
    let function ← factor stem arity count function
    let argument ← factor stem arity count argument
    let rebuilt := mkApp function argument
    if rebuilt.getAppFn.isConstOf loopName && rebuilt.getAppNumArgs == arity then
      let index ← count.get
      count.set (index + 1)
      let mut args := rebuilt.getAppArgs
      let condition ← publish (stem.appendAfter s!"_loop{index}_condition") args[arity-3]!
      let body ← publish (stem.appendAfter s!"_loop{index}_body") args[arity-1]!
      args := (args.set! (arity-3) condition).set! (arity-1) body
      return mkAppN rebuilt.getAppFn args
    return rebuilt
  | .mdata metadata body => return .mdata metadata (← factor stem arity count body)
  | .proj name index value => return .proj name index (← factor stem arity count value)
  | _ => return term
@[command_elab exposeWalkLoops] def elaborate : CommandElab := fun stx => do
  let `(expose_walk_loops $root:ident as $stem:ident) := stx | throwUnsupportedSyntax
  let stemName := (← getCurrNamespace) ++ stem.getId
  liftTermElabM do
    let rootName ← realizeGlobalConstNoOverloadWithInfo root
    unless #[`ArmFull.Functions.AArch64_S1Walk, `ArmFull.Functions.AArch64_S2Walk,
        `ArmFull.Functions.AArch64_S1Translate,
        `ArmFull.Functions.AArch64_S2Translate].contains rootName do
      throwError "source-loop extraction requires an actual frozen S1/S2 walk or translation-stage \
          root"
    let info ← getConstInfo rootName
    unless info.levelParams.isEmpty do throwError "unsupported polymorphic walk root"
    let loop ← getConstInfo loopName
    let arity ← forallTelescope loop.type fun args _ => pure args.size
    if arity < 4 then throwError "unexpected actual loop primitive signature"
    forallTelescopeReducing info.type fun args _ => do
      let call := mkAppN (mkConst rootName) args
      let rhs ← IsaWitness.Std.Kit.Pilot.PureInterface.expandOwn rootName call 32
      let (rhs,_) ← IsaWitness.Std.Kit.Pilot.PureInterface.fixSparseProofs rhs
      let count ← IO.mkRef 0
      let rhs ← factor stemName arity count rhs
      if (← count.get) == 0 then throwError "no actual walk loop found"
      let type ← mkForallFVars args (← mkEq call rhs)
      let value ← mkLambdaFVars args (← mkEqRefl call)
      let name := stemName.appendAfter "_source"
      addDecl (.thmDecl {name,levelParams := [],type,value})
      logInfo m!"{name}: {← count.get} actual loops factored; exact kernel-checked source equation"
end IsaWitness.Std.Kit.Tools.WalkLoops
end
