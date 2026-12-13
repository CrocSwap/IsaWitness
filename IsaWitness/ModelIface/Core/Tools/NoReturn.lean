/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Generic no-return interface producer. Continuation sharing and constructor-case
-- substitutions require proof-aware composition; each emitted result is checked against the actual
-- requested action by the kernel. Named facts are explicit theorem inputs, not model authentication
-- or permission to assume new premises.
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import ArmFull
public meta import Lean
@[expose] public section
meta section
register_option isawitness.sourceFrame.noReturnFacts : String := {
  defValue := ""
  descr := "Comma-separated fully qualified theorem names with a direct SuccessFrame.NeverReturns \
      conclusion. Applying a fact must leave no proof goals or metavariables; full compiled axiom \
          closure and model-origin checks remain separate."
}
end

namespace IsaWitness.Std.Kit.Tools.NoReturn
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
theorem never_ite {ε σ α : Type} (p : Prop) (dec : Decidable p)
    (yes no : EStateM ε σ α) (hy : NeverReturns yes) (hn : NeverReturns no) :
    NeverReturns (@ite (EStateM ε σ α) p dec yes no) := by
  cases dec with
  | isTrue h => simpa only [if_pos h] using hy
  | isFalse h => simpa only [if_neg h] using hn

meta section
open Lean Meta Elab Command Term
/-- Fully explicit global theorem facts only. Names select proof search; they never authenticate the
model. -/
def checkedFacts : MetaM (Array (Name × Name)) := do
  let raw : String := (← getOptions).get `isawitness.sourceFrame.noReturnFacts ""
  let mut result := #[]
  for entry in raw.splitOn "," do
    let entry := entry.trimAscii.toString
    if entry.isEmpty then continue
    let pieces := entry.splitOn "."
    if pieces.any String.isEmpty then throwError "no-return fact: malformed fully qualified name"
    let name := pieces.foldl (fun n part => Name.str n part) Name.anonymous
    let info ← getConstInfo name
    unless Lean.wasOriginallyTheorem (← getEnv) name do
      throwError "no-return fact must be a theorem: {name}"
    let rec conclusion : Expr → Expr
      | .forallE _ _ body _ => conclusion body
      | other => other
    let body := conclusion info.type
    unless body.isAppOf `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns do
      throwError "no-return fact must directly conclude SuccessFrame.NeverReturns: {name}"
    let some root := body.getAppArgs.back!.getAppFn.constName? |
      throwError "no-return fact must describe a named action: {name}"
    result := result.push (root,name)
  return result

def checkedFact? (action : Expr) (facts : Array (Name × Name)) : MetaM (Option Expr) := do
  let root := action.getAppFn.constName?
  for (factRoot,name) in facts do
    if root != some factRoot then continue
    let saved ← saveState
    let result? ← tryCatchRuntimeEx (do
      let target ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns #[action]
      let goal ← mkFreshExprSyntheticOpaqueMVar target
      let remaining ← goal.mvarId!.apply (← mkConstWithFreshMVarLevels name)
      unless remaining.isEmpty do throwError "no-return fact leaves proof obligations"
      let proof ← instantiateMVars goal
      if proof.hasMVar || proof.hasSorry then throwError "no-return fact is incomplete"
      return some proof) (fun _ => pure none)
    if let some proof := result? then return some proof
    saved.restore
  return none

partial def proveCore (action : Expr) (known : Array (Expr × Expr))
    (facts : Array (Name × Name)) (depth : Nat := 0) : MetaM Expr := do
  if depth > 512 then throwError "lifetime no-return: structural budget"
  let action := action.consumeMData.headBeta
  if let some proof ← checkedFact? action facts then return proof
  if let .letE name type value body _ := action then
    if value.isLambda && name.toString.startsWith "__do_jp" then
      withLetDecl name type value fun jp => do
        let .lam binder domain rest info := value | throwError "joinpoint shape"
        let universal ← withLocalDecl binder info domain fun argument => do
          let proof ← proveCore (rest.instantiate1 argument) known facts (depth+1)
          mkLambdaFVars #[argument] proof
        let proposition ← inferType universal
        withLetDecl `noReturnContinuation proposition universal fun evidence => do
          let result ← proveCore (body.instantiate1 jp) (known.push (jp,evidence)) facts (depth+1)
          mkLetFVars #[jp,evidence] result
    else
      proveCore (body.instantiate1 value) known facts (depth+1)
  else
    let head := action.getAppFn
    let args := action.getAppArgs
    for (jp,evidence) in known do
      if head == jp then
        return mkAppN evidence args
    if head.isConstOf `EStateM.throw then
      let .forallE _ _ result _ ← whnf (← inferType action)
                                            | throwError "throw: state binder missing"
      let result ← whnf result
      let parameters := result.getAppArgs
      unless result.isAppOfArity `EStateM.Result 3 do throwError "throw: unexpected result"
      return ← mkAppOptM `IsaWitness.Std.Kit.Core.SuccessFrame.never_throw
        #[some parameters[0]!,some parameters[1]!,some parameters[2]!,some args.back!]
    if (head.isConstOf `Bind.bind || head.isConstOf `EStateM.bind) && args.size >= 2 then
      let first := args[args.size-2]!
      let next := args.back!
      let .forallE binder domain _ info ← whnf (← inferType next) |
        throwError "no-return: missing bind continuation"
      let proof ← withLocalDecl binder info domain fun value => do
        mkLambdaFVars #[value] (← proveCore (mkApp next value) known facts (depth+1))
      return ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_bind_right #[first,next,proof]
    if head.isConstOf `ite && args.size == 5 then
      let yes ← proveCore args[3]! known facts (depth+1)
      let no ← proveCore args[4]! known facts (depth+1)
      return ← mkAppM `IsaWitness.Std.Kit.Tools.NoReturn.never_ite
        #[args[1]!,args[2]!,args[3]!,args[4]!,yes,no]
    if let .const recursor _ := head then
      if let .recInfo info ← getConstInfo recursor then
        let reduced ← whnfCore action
        if reduced != action then return ← proveCore reduced known facts (depth+1)
        let some major := args[info.getMajorIdx]? | throwError "case: missing major"
        unless major.isFVar
            do throwError "case: major is not a variable: {recursor}, {← ppExpr major}"
        let majorType ← whnf (← inferType major)
        let .const typeName _ := majorType.getAppFn | throwError "case: unknown data type"
        let .inductInfo data ← getConstInfo typeName | throwError "case: not data"
        if data.isRec || data.numIndices != 0 || data.ctors.length > 16 then
          throwError "case: recursive/indexed/large data refused"
        let expected ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns #[action]
        let goal ← mkFreshExprSyntheticOpaqueMVar expected
        for branch in ← goal.mvarId!.cases major.fvarId! do
          branch.mvarId.withContext do
            let target ← instantiateMVars (← branch.mvarId.getType)
            unless target.isAppOf `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns do
              throwError "case: target changed"
            let mapped := known.map fun (jp,proof) => (branch.subst.apply jp,branch.subst.apply
                                                         proof)
            let proof ← proveCore target.getAppArgs.back! mapped facts (depth+1)
            branch.mvarId.assign proof
        let result ← instantiateMVars goal
        if result.hasMVar || result.hasSorry then throwError "case: incomplete proof"
        return result
    if let .const name levels := head then
      if (`ArmFull.Functions).isPrefixOf name ||
         name == `ArmFull.sailThrow || name == `Prod.casesOn ||
         name == `Sail.ConcurrencyInterfaceV1.PreSail.sailThrow then
        let .defnInfo definition ← getConstInfo name |
          throwError "no-return: expected actual source definition"
        let value := definition.value.instantiateLevelParams definition.levelParams levels
        return ← proveCore (mkAppN value args) known facts (depth+1)
    throwError "no-return: unsupported head {head.constName?}; action {← ppExpr action}"

/-- Checked no-return search. Unknown forms, unresolved facts and unsupported recursion refuse. -/
def prove (action : Expr) (facts : Array (Name × Name) := #[]) : MetaM Expr :=
  proveCore action #[] facts

def elaborateInput (name input : Syntax) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM do
    let input ← elabTerm input none
    synthesizeSyntheticMVarsNoPostponing
    let input ← instantiateMVars input
    if input.hasMVar then throwError "no-return: unresolved input"
    let facts ← checkedFacts
    lambdaTelescope input fun args action => do
      let root := action.getAppFn.constName?.getD .anonymous
      let environment ← getEnv
      let some index := environment.getModuleIdxFor? root |
        throwError "no-return: root is not imported"
      unless (`ArmFull.Functions).isPrefixOf root &&
          (`ArmFull.Fn).isPrefixOf environment.header.moduleNames[index.toNat]! do
        throwError "no-return: expected an imported model action; origin is checked separately"
      let expected ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns #[action]
      let proof ← prove action facts
      unless ← withTransparency .all (isDefEq (← inferType proof) expected) do
        throwError "no-return: requested source action changed"
      let proof ← instantiateMVars proof
      let type ← mkForallFVars args expected
      let value ← mkLambdaFVars args proof
      if value.hasMVar || value.hasSorry || value.hasFVar then
        throwError "no-return: incomplete or unclosed proof"
      withTransparency .all (check type)
      addDecl (.thmDecl {name,levelParams := [],type,value})
      logInfo m!"source no-return {name}: checked requested action; no new premise supplied"

syntax (name := sourceNoReturnCmd) "source_no_return " ident " : " term : command
@[command_elab sourceNoReturnCmd]
def elaborateSource : CommandElab := fun stx => do
  let `(source_no_return $name:ident : $input:term) := stx | throwUnsupportedSyntax
  elaborateInput name input
end
end IsaWitness.Std.Kit.Tools.NoReturn
