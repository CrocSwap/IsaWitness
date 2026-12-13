/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: MetaM-only recipe interpreter. Types and calls are reflected from the frozen model;
-- Driver/PureInterface construct equations, and the kernel checks every emitted declaration.
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public meta import Lean

public section
meta section
open Lean Meta Elab Command
namespace IsaWitness.Std.Kit.Pilot.ModelInterfaceGenerator
syntax (name := deriveModelIface) "derive_model_interface " ident " as " ident : command
private def runCommandText (source : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command source with
  | .error error => throwError "generated command failed to parse: {error}"
  | .ok command => elabCommand command
@[command_elab deriveModelIface] def elabRecipe : CommandElab := fun stx => do
  let root := stx[1]
  let stemText := stx[3].getId.toString
  let (bodyText, stateful) ← liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo root
    unless (`ArmFull.Functions).isPrefixOf name do throwError "expected a frozen model function"
    let info ← getConstInfo name
    unless info.levelParams.isEmpty do throwError "polymorphic roots need an explicit recipe"
    forallTelescopeReducing info.type fun args result => do
      let call := mkAppN (mkConst name) args
      let body ← mkLambdaFVars args call
      let printed ← withOptions (fun opts => opts.setBool `pp.funBinderTypes true) (ppExpr body)
      pure (printed.pretty,result.getAppFn.isConstOf ``EStateM.Result)
  if stateful then
    runCommandText s!"drive_interface {stemText}_native, {stemText}_eq, {stemText}_spec : \
        {bodyText}"
  else
    runCommandText s!"pure_interface {stemText}_spec : {bodyText}"
  runCommandText s!"#print axioms {stemText}_spec"

syntax (name := deriveModelView) "derive_model_view " ident " as " ident
  &" abstracting " "[" ident,* "]" : command

/-- Abstract actual source operands using explicit equality evidence. No profile is constructed
here. -/
private partial def abstractOperands (remaining : List Name) (rhs proof : Expr)
    (binders : Array Expr) (finish : Expr → Expr → Array Expr → MetaM Unit) : MetaM Unit := do
  match remaining with
  | [] => finish rhs proof binders
  | operand :: rest =>
    let actual := mkConst operand
    unless rhs.getUsedConstants.contains operand do
      throwError "source view does not use requested operand {operand}"
    let info ← getConstInfo operand
    unless info.levelParams.isEmpty do throwError "polymorphic source operands need explicit levels"
    withLocalDeclD (Name.mkSimple (operand.getString! ++ "_field")) info.type fun field => do
      withLocalDeclD (Name.mkSimple (operand.getString! ++ "_agreement"))
          (← mkEq actual field) fun agreement => do
        let replaced := rhs.replace fun e => if e == actual then some field else none
        let context ← mkLambdaFVars #[field] replaced
        let step ← mkAppM ``congrArg #[context,agreement]
        let composed ← mkEqTrans proof step
        abstractOperands rest replaced composed (binders ++ #[field,agreement]) finish

@[command_elab deriveModelView] def elabModelView : CommandElab := fun stx => do
  let `(derive_model_view $root:ident as $stem:ident abstracting [$operands:ident,*]) := stx
    | throwUnsupportedSyntax
  let theoremName := (← getCurrNamespace) ++ stem.getId.appendAfter "_spec"
  liftTermElabM do
    let rootName ← realizeGlobalConstNoOverloadWithInfo root
    unless (`ArmFull.Functions).isPrefixOf rootName do throwError "expected a frozen model function"
    let info ← getConstInfo rootName
    unless info.levelParams.isEmpty do throwError "polymorphic source roots need explicit levels"
    let operands ← operands.getElems.toList.mapM fun operand => do
      let name ← realizeGlobalConstNoOverloadWithInfo operand
      unless (`ArmFull.Functions).isPrefixOf name do throwError "expected a frozen model operand"
      return name
    unless operands.eraseDups.length == operands.length do throwError "duplicate source operand"
    for operand in operands do
      let operandInfo ← getConstInfo operand
      if operands.any (operandInfo.type.getUsedConstants.contains ·) then
        throwError "dependent source operand types need an explicit recipe"
    forallTelescopeReducing info.type fun args _ => do
      for arg in args do
        let argType ← inferType arg
        if operands.any (argType.getUsedConstants.contains ·) then
          throwError "dependent source argument types need an explicit recipe"
      let call := mkAppN (mkConst rootName) args
      let rhs ← IsaWitness.Std.Kit.Pilot.PureInterface.expandOwn rootName call 32
      let (rhs,_) ← IsaWitness.Std.Kit.Pilot.PureInterface.fixSparseProofs rhs
      let unresolved := rhs.getUsedConstants.filter fun name =>
        name == rootName || rootName.isPrefixOf name ||
        ((`ArmFull.Functions).isPrefixOf name &&
          (name.getString!.startsWith "match_" || name.getString!.startsWith "_sparseCasesOn" ||
              name.getString!.startsWith "_proof"))
      unless unresolved.isEmpty
          do throwError "source view retains unresolved root auxiliaries {unresolved}"
      abstractOperands operands rhs (← mkEqRefl call) #[] fun rhs proof bindings => do
        let type ← mkForallFVars (args ++ bindings) (← mkEq call rhs)
        let value ← mkLambdaFVars (args ++ bindings) proof
        addDecl (.thmDecl {name := theoremName,levelParams := [],type,value})
        logInfo m!"interface {theoremName}: checked source decomposition; abstracted \
            operands={operands}"
  runCommandText s!"#print axioms {theoremName}"


syntax (name := deriveMemoryLeaves) "derive_memory_leaf_interfaces" : command

/-- Primitive runtime equations instantiated only at the actual model state/exception types. -/
@[command_elab deriveMemoryLeaves] def elabMemoryLeaves : CommandElab := fun _ => do
  runCommandText "drive_interface readByte_native, readByte_eq, readByte_spec : fun (address : \
      Nat) (value : BitVec 8) (s : SequentialState Regs oracleChoiceSource) (present : \
          s.mem[address]? = some value) => (Sail.ConcurrencyInterfaceV1.PreSail.readByte address : \
              SailM (BitVec 8)) s"
  runCommandText "drive_interface writeByte_native, writeByte_eq, writeByte_spec : fun (address : \
      Nat) (value : BitVec 8) (s : SequentialState Regs oracleChoiceSource) => \
          (Sail.ConcurrencyInterfaceV1.PreSail.writeByte address value : SailM PUnit) s"
  runCommandText "drive_interface readAbsent_native, readAbsent_eq, readAbsent_spec : fun (address \
      : Nat) (s : SequentialState Regs oracleChoiceSource) (absent : s.mem[address]? = none) => \
          (Sail.ConcurrencyInterfaceV1.PreSail.readByte address : SailM (BitVec 8)) s"
  runCommandText "#print axioms readByte_spec"
  runCommandText "#print axioms readAbsent_spec"
  runCommandText "#print axioms writeByte_spec"


syntax (name := deriveInterfaceGuards) "derive_interface_guards " ident " as " ident : command

/-- Name pure decision predicates from an existing checked equation; never fabricate a window
geometry. -/
@[command_elab deriveInterfaceGuards] def elabInterfaceGuards : CommandElab := fun stx => do
  let `(derive_interface_guards $source:ident as $stem:ident) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ stem.getId
  liftTermElabM do
    let sourceName ← realizeGlobalConstNoOverloadWithInfo source
    let info ← getConstInfo sourceName
    unless info.levelParams.isEmpty
        do throwError "polymorphic source equations need explicit levels"
    forallTelescopeReducing info.type fun args result => do
      let some (_,lhs,rhs) := result.eq? | throwError "expected a checked equality interface"
      let rhs ← zetaReduce rhs
      let guards ← IO.mkRef (#[] : Array (Expr × Expr))
      let named ← Lean.Meta.transform rhs (post := fun term => do
        unless (term.getAppFn.isConstOf ``ite || term.getAppFn.isConstOf ``dite) &&
            term.getAppNumArgs ≥ 5 do
          return .continue
        let condition := term.getArg! 1
        if condition.hasLooseBVars
            then throwError "decision predicate captures an unnamed local binder"
        let entries ← guards.get
        let namedCondition ← match entries.find? (fun entry => entry.1 == condition) with
          | some entry => pure entry.2
          | none => do
            let pureCondition ← IsaWitness.Std.Kit.Pilot.PureInterface.expandModel condition 64
            let residual := pureCondition.getUsedConstants.filter
                              ((`ArmFull.Functions).isPrefixOf ·)
            unless residual.isEmpty
                do throwError "decision predicate retains model calls {residual}"
            let used := (collectFVars {} pureCondition).fvarSet
            let parameters := args.filter (fun arg => used.contains arg.fvarId!)
            let value ← mkLambdaFVars parameters pureCondition
            let type ← inferType value
            let name := base.appendAfter ("_guard" ++ toString entries.size)
            addDecl (.defnDecl
                {name,levelParams := [],type,value,hints := .abbrev,
                  safety := .safe}) (forceExpose := true)
            let application := mkAppN (mkConst name) parameters
            guards.modify (·.push (condition,application))
            pure application
        return .done (mkAppN term.getAppFn (term.getAppArgs.set! 1 namedCondition)))
      let guards ← guards.get
      if guards.isEmpty then throwError "checked interface has no decision predicates"
      let type ← mkForallFVars args (← mkEq lhs named)
      let value ← mkLambdaFVars args (mkAppN (mkConst sourceName) args)
      addDecl (.thmDecl {name := base.appendAfter "_spec",levelParams := [],type,value})
      let mut outside := mkConst ``True
      for (_,guard) in guards.reverse do
        outside ← mkAppM ``And #[mkApp (mkConst ``Not) guard,outside]
      let used := (collectFVars {} outside).fvarSet
      let parameters := args.filter (fun arg => used.contains arg.fvarId!)
      let value ← mkLambdaFVars parameters outside
      let type ← inferType value
      addDecl (.defnDecl
          {name := base.appendAfter "_ordinary",levelParams := [],type,value,
            hints := .abbrev,safety := .safe}) (forceExpose := true)
      logInfo m!"interface {base}: {guards.size} exact source decision predicates, explicit source \
          agreement retained"
  runCommandText s!"#print axioms {base.appendAfter "_spec"}"


syntax (name := deriveInterfaceUpdates) "derive_interface_updates " ident " as " ident : command

/-- Extract actual closed-index bit updates from a checked source equation.  The rewritten
source equation retains all control flow and effects; local bit laws use generic math only. -/
@[command_elab deriveInterfaceUpdates] def elabInterfaceUpdates : CommandElab := fun stx => do
  let `(derive_interface_updates $source:ident as $stem:ident) := stx | throwUnsupportedSyntax
  let base := (← getCurrNamespace) ++ stem.getId
  liftTermElabM do
    let sourceName ← realizeGlobalConstNoOverloadWithInfo source
    let info ← getConstInfo sourceName
    unless info.levelParams.isEmpty
        do throwError "polymorphic source equations need explicit levels"
    forallTelescopeReducing info.type fun args result => do
      let some (_,lhs,rhs) := result.eq? | throwError "expected a checked equality interface"
      unless lhs.getAppFn.isConst && (`ArmFull.Functions).isPrefixOf lhs.getAppFn.constName! do
        throwError "update extraction requires an actual frozen-model source equation"
      let entries ← IO.mkRef (#[] : Array (Expr × Expr × Expr × Name))
      let named ← Lean.Meta.transform rhs (post := fun term => do
        unless term.getAppFn.isConstOf ``Sail.BitVec.update && term.getAppNumArgs == 4 do
          return .continue
        let width := term.getArg! 0
        let atBit := term.getArg! 2
        let bitValue := term.getArg! 3
        for closed in #[width,atBit,bitValue] do
          if closed.hasLooseBVars || closed.hasFVar || closed.hasMVar then
            throwError "source update has a nonclosed width, index or bit value"
        let entriesNow ← entries.get
        let updater ← match entriesNow.find? (fun e => e.1 == width && e.2.1 == atBit && e.2.2.1 ==
                                                         bitValue) with
          | some e => pure e.2.2.2
          | none => do
            let updater := base.appendAfter ("_update" ++ toString entriesNow.size)
            withLocalDeclD `value (mkApp (mkConst ``BitVec) width) fun value => do
              let body := mkAppN term.getAppFn #[width,value,atBit,bitValue]
              let valueDef ← mkLambdaFVars #[value] body
              let type ← inferType valueDef
              addDecl (.defnDecl
                  {name := updater,levelParams := [],type,value := valueDef,hints := .abbrev,
                    safety := .safe}) (forceExpose := true)
              withLocalDeclD `i (mkConst ``Nat) fun i => do
                let neq ← mkAppM ``Ne #[i,atBit]
                withLocalDeclD `other neq fun other => do
                  let proof ← mkAppM ``IsaWitness.Std.Kit.BitFieldSummary.getLsbD_update_other
                                #[value,bitValue,atBit,i,other]
                  let valueProof ← mkLambdaFVars #[value,i,other] proof
                  let conclusion ← inferType proof
                  let namedConclusion := conclusion.replace fun e =>
                    if e == body then some (mkApp (mkConst updater) value) else none
                  let type ← mkForallFVars #[value,i,other] namedConclusion
                  addDecl (.thmDecl {name := updater.appendAfter
                                               "_other",levelParams := [],type,value := valueProof})
              withLocalDeclD `mask (mkApp (mkConst ``BitVec) width) fun mask => do
                let selected ← mkAppM ``BitVec.getLsbD #[mask,atBit]
                withLocalDeclD `selected (← mkEq selected (mkConst ``Bool.true)) fun selected => do
                  let proof ← mkAppM ``IsaWitness.Std.Kit.BitFieldSummary.masked_update
                                #[value,mask,bitValue,atBit,selected]
                  let conclusion ← inferType proof
                  let namedConclusion := conclusion.replace fun e =>
                    if e == body then some (mkApp (mkConst updater) value) else none
                  let type ← mkForallFVars #[value,mask,selected] namedConclusion
                  let proof ← mkLambdaFVars #[value,mask,selected] proof
                  addDecl (.thmDecl {name := updater.appendAfter
                                               "_masked",levelParams := [],type,value := proof})
            entries.modify (·.push (width,atBit,bitValue,updater))
            pure updater
        return .done (mkApp (mkConst updater) (term.getArg! 1)))
      let entries ← entries.get
      if entries.isEmpty then throwError "checked interface has no closed-index Sail bit updates"
      if named.getUsedConstants.contains ``Sail.BitVec.update then
        throwError "source equation retains an unsupported partial bit update"
      let type ← mkForallFVars args (← mkEq lhs named)
      let value ← mkLambdaFVars args (mkAppN (mkConst sourceName) args)
      addDecl (.thmDecl {name := base.appendAfter "_spec",levelParams := [],type,value})
      logInfo m!"interface {base}: {entries.size} actual source bit updates; complete source \
          equation retained"
  runCommandText s!"#print axioms {base.appendAfter "_spec"}"

end IsaWitness.Std.Kit.Pilot.ModelInterfaceGenerator

end
