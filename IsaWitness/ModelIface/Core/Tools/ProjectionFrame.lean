/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Bounded proof-producing source adapter for projection preservation.
-- Every result is kernel checked. Unknown source forms and recursion refuse; actual until loops use
-- symbolic induction.
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public meta import Lean
public section
meta section
open Lean Meta Elab Command Term
namespace IsaWitness.Std.Kit.Tools.ProjectionFrame

/-- Step-by-step progress of `source_projection_frame` (`set_option trace.Kit.projectionFrame
true`). -/
initialize registerTraceClass `Kit.projectionFrame
private inductive FrameMode where
  | allResults
  | successfulReturns
  deriving BEq
private def frameName (mode : FrameMode) : Name :=
  if mode == .allResults then `IsaWitness.Std.Kit.Core.ObservationFrame.Preserves
  else `IsaWitness.Std.Kit.Core.SuccessFrame.Preserves
private def frameLaw (mode : FrameMode) (name : Name) : Name :=
  if mode == .allResults then name
  else (`IsaWitness.Std.Kit.Core.SuccessFrame).str name.getString!
private def frameType (mode : FrameMode) (project action : Expr) : MetaM Expr :=
  mkAppM (frameName mode) #[project,action]

register_option isawitness.sourceFrame.writeTactic : String := {
  defValue := ""
  descr := "Tactic (source text) for a write premise `project (stateOf (write s)) = project s` \
      that definitional     unfolding and value framing leave open; set by \
          `source_footprint_frame` (Kit.Tools.FootprintProjection)"
}

/-- Opt-in write-premise fallback (`isawitness.sourceFrame.writeTactic`): unfold the projection's
head definition
and every `Footprint` constant, then run the configured tactic on `lhs = rhs`. `none` unless it
closes the goal
without holes; the proof is kernel-checked with the rest. -/
private def writeTacticEq? (project lhs rhs : Expr) : MetaM (Option Expr) := do
  let raw := isawitness.sourceFrame.writeTactic.get (← getOptions)
  if raw.isEmpty then return none
  let env ← getEnv
  let head? := project.getAppFn.constName?
  let isFootprint (n : Name) : Bool := match env.find? n with
    | some info => info.hasValue && info.type.isConstOf `IsaWitness.Std.Footprint
    | none => false
  let unfold (n : Name) : Bool := head? == some n || isFootprint n
  let lhs' ← deltaExpand lhs unfold
  let rhs' ← deltaExpand rhs unfold
  let stx ← match Parser.runParserCategory env `tactic raw with
    | .ok stx => pure stx
    | .error e => throwError "projection frame: writeTactic does not parse: {e}"
  -- a failed attempt may log (e.g. unsolved goals); keep the message log as it was
  let messages := (← getThe Core.State).messages
  -- `.inl msgs`: the tactic recovered from errors (its proof contains `sorry`, or it logged an
  -- error); `.inr r`: the ordinary outcome (`some` proof, or `none` when not closed)
  let outcome : Sum (List String) (Option Expr) ← try
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs' rhs')
    let rest ← Lean.Elab.Term.TermElabM.run' <| Lean.Elab.Term.withoutErrToSorry <|
      Lean.Elab.Tactic.run goal.mvarId! (Lean.Elab.Tactic.withoutRecover
          (Lean.Elab.Tactic.evalTactic stx))
    -- errors the tactic run logged (a nested elaboration can log an error and leave a synthetic
    -- `sorry`)
    let added := (← getThe Core.State).messages.toList.drop messages.toList.length
    let errs := added.filter (·.severity == .error)
    let texts ← errs.mapM (·.toString)
    modifyThe Core.State fun st => { st with messages }
    let proof ← instantiateMVars goal
    if proof.hasSorry || !errs.isEmpty then pure (.inl texts) else
    if !rest.isEmpty || proof.hasMVar then
      trace[Kit.projectionFrame]
          m!"writeTactic did not close the premise ({rest.length} goals left, or an incomplete \
              proof)"
      pure (.inr none)
    else
      let lctx ← getLCtx
      let stray := (collectFVars {} proof).fvarIds.filter (!lctx.contains ·)
      if !stray.isEmpty then
        trace[Kit.projectionFrame]
            m!"writeTactic proof has {stray.size} variables outside the context"
        pure (.inr none)
      else pure (.inr (some (← mkExpectedTypeHint proof (← mkEq lhs rhs))))
  catch e =>
    modifyThe Core.State fun st => { st with messages }
    trace[Kit.projectionFrame] m!"writeTactic failed on {lhs'} = {rhs'}: {e.toMessageData}"
    pure (.inr none)
  -- Last gate before the term enters the summary: a tactic that recovered from errors fails loudly,
  -- with the errors (e.g. a write outside the footprint), instead of being a silent "not closed".
  match outcome with
  | .inl msgs => throwError "projection frame: writeTactic `{raw}` recovered from errors on {lhs'} \
      = {rhs'}: {msgs}"
  | .inr r => return r

-- Close each conversion at the kernel boundary instead of unfolding arbitrary
-- irreducible model values during Meta definitional-equality search.
private def checkRequested (proof expected : Expr) : MetaM Expr := do
  let actual ← inferType proof
  if actual == expected then return proof
  if ← isDefEq actual expected then return ← mkExpectedTypeHint proof expected
  let parameters := (← getLCtx).getFVars
  let type ← mkForallFVars parameters expected
  let value ← mkLambdaFVars parameters proof
  withTransparency .all (check type)
  if value.hasMVar || value.hasSorry then
    throwError "projection frame: incomplete requested-statement bridge"
  let name ← mkFreshUserName `source_frame_requested
  addDecl (.thmDecl {name,levelParams := [],type,value})
  return mkAppN (mkConst name) parameters

private def splitRecursor? (target : Expr) (recursor : Name) (args : Array Expr)
    (close : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let .recInfo info ← getConstInfo recursor | return none
  let majorIndex := info.getMajorIdx
  let some major := args[majorIndex]? | return none
  if major.hasLooseBVars then return none
  let type ← whnf (← inferType major)
  let .const typeName _ := type.getAppFn | return none
  let .inductInfo data ← getConstInfo typeName | return none
  if data.isRec || data.numIndices != 0 || data.ctors.length > 128 then return none
  let saved ← saveState
  let proof? ← tryCatchRuntimeEx (do
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let (majorVar, splitGoal) ← if major.isFVar then pure (major.fvarId!,goal.mvarId!) else do
      let mut targets : Array GeneralizeArg := #[{ expr := major }]
      for extra in args.extract (majorIndex+1) args.size do
        if !extra.isLambda && ((← inferType extra).find? (· == major) |>.isSome) then
          targets := targets.push { expr := extra }
      let (variables,goal) ← goal.mvarId!.generalize targets
      pure (variables[0]!,goal)
    for branch in ← splitGoal.cases majorVar do
      branch.mvarId.withContext do
        let expected ← instantiateMVars (← branch.mvarId.getType)
        let some proof ← close expected
                           | throwError "projection frame: constructor branch remains open"
        unless ← isDefEq (← inferType proof) expected do
          throwError "projection frame: constructor branch changed its target"
        branch.mvarId.assign proof
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry then return none
    return some proof) (fun _ => pure none)
  if proof?.isNone then saved.restore
  return proof?

private structure Cache where
  actions : IO.Ref (Std.HashMap Expr Expr)
  summaries : IO.Ref (NameMap Name)
  pending : IO.Ref NameSet
  stem : Name
  mode : FrameMode := .allResults
  checkedLeaves : Array (Name × Name) := #[]
  /-- Section instance variables (e.g. `[ForArch]`) kept in scope for callee summaries: each
  summary abstracts them first and every use applies them. -/
  sectionInsts : Array Expr := #[]
  /-- The local context and instances that hold exactly the section variables. -/
  sectionLCtx : LocalContext := {}
  sectionLocalInsts : LocalInstances := #[]

-- Only a checked impossibility of ordinary return permits successful-only
-- framing to skip an action's intermediate mutations.
private partial def proveNever (action : Expr) (depth : Nat := 0) : MetaM Expr := do
  if depth > 96 then throwError "projection frame: no-return structural budget exhausted"
  let action := action.consumeMData.headBeta
  let target ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns #[action]
  -- Named facts are cheap exact-root attempts. Structural extension is reserved
  -- for shared do-continuations; ordinary actions retain the existing traversal.
  let facts ← IsaWitness.Std.Kit.Tools.NoReturn.checkedFacts
  if let some proof ← IsaWitness.Std.Kit.Tools.NoReturn.checkedFact? action facts then
    return ← checkRequested proof target
  if let .letE name _ value _ _ := action then
    if value.isLambda && name.toString.startsWith "__do_jp" then
      let savedShared ← saveState
      let shared? ← tryCatchRuntimeEx (do
        let proof ← Core.withCurrHeartbeats <|
          withTheReader Core.Context (fun context => {context with maxHeartbeats := 5000 * 1000}) <|
            IsaWitness.Std.Kit.Tools.NoReturn.prove action facts
        return some (← checkRequested proof target)) (fun _ => pure none)
      if let some proof := shared? then return proof
      savedShared.restore
  let head := action.getAppFn
  let args := action.getAppArgs
  if head.isConstOf `EStateM.throw then
    let .forallE _ _ resultType _ ← whnf (← inferType action) |
      throwError "projection frame: thrown action has no state binder"
    let resultType ← whnf resultType
    let parameters := resultType.getAppArgs
    unless resultType.isAppOfArity `EStateM.Result 3 do
      throwError "projection frame: thrown action has unexpected result type"
    let proof ← mkAppOptM `IsaWitness.Std.Kit.Core.SuccessFrame.never_throw
      #[some parameters[0]!,some parameters[1]!,some parameters[2]!,some args.back!]
    return ← checkRequested proof target
  if (head.isConstOf `Bind.bind || head.isConstOf `EStateM.bind) && args.size >= 2 then
    let first := args[args.size-2]!
    let next := args.back!
    let .forallE name domain _ info ← whnf (← inferType next) |
      throwError "projection frame: no-return continuation has unexpected type"
    let saved ← saveState
    let tailResult? ← tryCatchRuntimeEx (do
      let tailProof ← withLocalDecl name info domain fun value => do
        mkLambdaFVars #[value] (← proveNever (mkApp next value) (depth+1))
      let ordinary? ← tryCatchRuntimeEx (do
        let proof ← checkRequested
          (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_bind_right #[first,next,tailProof])
               target
        pure (some proof)) (fun _ => pure none)
      if let some proof := ordinary? then return some proof
      let firstHead := first.getAppFn
      let lifted? ← tryCatchRuntimeEx (do
        unless firstHead.isConstOf `liftM || firstHead.isConstOf `MonadLiftT.monadLift ||
            firstHead.isConstOf `MonadLift.monadLift || firstHead.isConstOf `ExceptT.lift do
          throwError "not a lift prefix"
        let proof ← checkRequested
          (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_except_bind_lift
            #[first.getAppArgs.back!,next,tailProof]) target
        pure (some proof)) (fun _ => pure none)
      if let some proof := lifted? then return some proof
      let .forallE stateName stateType _ stateInfo ← whnf (← inferType first) |
        throwError "projection frame: ExceptT prefix has no state binder"
      let noEarly ← withLocalDecl stateName stateInfo stateType fun before => do
        let outcome ← whnfCore (mkApp first before)
        unless outcome.isAppOf `EStateM.Result.ok do
          throwError "projection frame: prefix does not expose an ordinary return"
        let outer := outcome.getAppArgs
        let value ← whnfCore outer[outer.size-2]!
        unless value.isAppOf `Except.ok do
          throwError "projection frame: prefix may return an inner error"
        let resultType ← whnf (← inferType outcome)
        let resultArgs := resultType.getAppArgs
        let innerArgs := resultArgs.back!.getAppArgs
        let proof ← mkAppOptM `IsaWitness.Std.Kit.Core.SuccessFrame.ok_not_inner_error
          #[some resultArgs[0]!,some innerArgs[0]!,some resultArgs[1]!,some innerArgs[1]!,
            some value.getAppArgs.back!,some outer.back!]
        mkLambdaFVars #[before] proof
      let noEarlyType ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.NoEarlyError #[first]
      let noEarly ← checkRequested noEarly noEarlyType
      let proof ← checkRequested
        (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_except_bind_right
          #[first,next,noEarly,tailProof]) target
      pure (some proof)) (fun _ => pure none)
    if let some proof := tailResult? then return proof
    saved.restore
    let firstProof ← proveNever first (depth+1)
    try
      return ← checkRequested
        (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_bind_left #[first,next,firstProof])
             target
    catch _ =>
      return ← checkRequested
        (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_except_bind_left
             #[first,next,firstProof]) target
  if head.isConstOf `liftM || head.isConstOf `MonadLiftT.monadLift || head.isConstOf
      `MonadLift.monadLift ||
      head.isConstOf `ExceptT.lift then
    let source := args.back!
    let never ← proveNever source (depth+1)
    if ← isDefEq (← inferType never) target then return never
    let .forallE _ _ result _ ← whnf (← inferType action) |
      throwError "projection frame: nonreturning lift has no state binder"
    let result ← whnf result
    let output ← whnf result.getAppArgs.back!
    unless output.isAppOfArity `Except 2 do
      throwError "projection frame: nonreturning lift changed its result type"
    return ← checkRequested (← mkAppOptM `IsaWitness.Std.Kit.Core.SuccessFrame.never_except_lift
      #[none,some output.getAppArgs[0]!,none,none,some source,some never]) target
  if head.isConstOf `Functor.map || head.isConstOf `EStateM.map then
    let source := args.back!
    let mapping := args[args.size-2]!
    let never ← proveNever source (depth+1)
    try
      return ← checkRequested
        (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_map #[source,mapping,never]) target
    catch _ =>
      return ← checkRequested
        (← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_except_map #[source,mapping,never])
             target
  if action.isLambda then
    let .forallE name stateType _ info ← whnf (← inferType action) |
      throwError "projection frame: no-return primitive has no state binder"
    let proof ← withLocalDecl name info stateType fun before => do
      let outcome ← whnfCore (mkApp action before)
      unless outcome.getAppFn.isConstOf `EStateM.Result.error do
        throwError "projection frame: primitive may return successfully"
      let values := outcome.getAppArgs
      let resultType ← whnf (← inferType outcome)
      let resultValueType := resultType.getAppArgs.back!
      let impossible ← mkAppOptM `IsaWitness.Std.Kit.Core.SuccessFrame.error_not_ok
        #[none,none,some resultValueType,some values[values.size-2]!,some values.back!]
      mkLambdaFVars #[before] impossible
    return ← checkRequested proof target
  if let .const recursor _ := head then
    if (← getConstInfo recursor) matches .recInfo _ then
      let reduced ← whnfCore action
      if reduced != action then
        return ← checkRequested (← proveNever reduced (depth+1)) target
      let failure ← IO.mkRef (none : Option MessageData)
      let proof? ← splitRecursor? target recursor args fun branchTarget => do
        forallTelescope branchTarget fun parameters conclusion => do
          unless conclusion.isAppOf `IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns do
            failure.set (some m!"no-return branch target changed form: {← ppExpr branchTarget}")
            return none
          try
            let proof ← proveNever conclusion.getAppArgs.back! (depth+1)
            return some (← mkLambdaFVars parameters proof)
          catch error =>
            failure.set (some error.toMessageData)
            return none
      if let some proof := proof? then return ← checkRequested proof target
      if let some error ← failure.get then throwError "no-return constructor branch: {error}"
  if let .const name levels := head then
    if (`ArmFull.Functions).isPrefixOf name then
      if let .defnInfo definition ← getConstInfo name then
        let body := definition.value.instantiateLevelParams definition.levelParams levels
        let expanded := (mkAppN body args).headBeta
        if expanded != action then
          return ← checkRequested (← proveNever expanded (depth+1)) target
  if let some unfolded ← unfoldDefinition? action then
    if unfolded != action then
      return ← checkRequested (← proveNever unfolded (depth+1)) target
  let reduced ← whnfCore action
  if reduced != action then
    return ← checkRequested (← proveNever reduced (depth+1)) target
  throwError "projection frame: no checked no-return law for {head.constName?}"

mutual
  private partial def prove (cache : Cache) (project action : Expr) (depth : Nat) : MetaM Expr := do
    let key := action.consumeMData.headBeta
    -- The caches are IO refs and survive `saveState`/`restore`: an entry whose callee summaries
    -- were rolled back with a failed attempt is dropped, not reused.
    let env ← getEnv
    if let some cached := (← cache.actions.get)[key]? then
      unless cached.getUsedConstants.all env.contains do
        cache.actions.modify (·.erase key)
    if let some cached := (← cache.actions.get)[key]? then
      let context ← getLCtx
      let used := (collectFVars {} cached).fvarSet
      if used.toList.all (fun id => (context.find? id).isSome) then
        let expected ← frameType cache.mode project action
        unless ← isDefEq (← inferType cached) expected do
          throwError "projection frame: cached proof has a different requested statement"
        return ← mkExpectedTypeHint cached expected
    unless cache.checkedLeaves.isEmpty do
      let target ← frameType cache.mode project action
      if let some proof ← ProjectionFrameLeaves.checkedFact? target key cache.checkedLeaves then
        return ← checkRequested proof target
    let head := key.getAppFn
    let args := key.getAppArgs
    if let .const root levels := head then
      let segment := root.getString!
      let closedProject := !project.hasAnyFVar (fun id => !cache.sectionInsts.contains (.fvar id))
      if (`ArmFull.Functions).isPrefixOf root && closedProject &&
          !segment.startsWith "match_" && !segment.startsWith "_sparseCasesOn" then
        let useSummary (name : Name) : MetaM Expr := do
          if segment == "DecodePGS" then trace[Kit.projectionFrame]
                                           m!"DecodePGS summary application"
          let proof := mkAppN (mkConst name) (cache.sectionInsts ++ args)
          let expected ← frameType cache.mode project action
          if segment == "DecodePGS" then trace[Kit.projectionFrame]
                                           m!"DecodePGS expected type built"
          let actual ← inferType proof
          if segment == "DecodePGS" then
            trace[Kit.projectionFrame] m!"DecodePGS summary type inferred"
            trace[Kit.projectionFrame] m!"requested action: {← ppExpr action}"
            trace[Kit.projectionFrame] m!"summary statement: {← ppExpr actual}"
          unless ← isDefEq actual expected do
            throwError "projection frame: callee summary changed the requested action"
          if segment == "DecodePGS" then trace[Kit.projectionFrame]
                                           m!"DecodePGS summary statement verified"
          mkExpectedTypeHint proof expected
        if let some name := (← cache.summaries.get).find? root then
          if env.contains name then return ← useSummary name
          cache.summaries.modify (·.erase root)
        if (← cache.pending.get).contains root then
          throwError "projection frame: recursive model callee requires an induction law: {root}"
        let info ← getConstInfo root
        let buildSummary : MetaM (Option Name) :=
            withLCtx cache.sectionLCtx cache.sectionLocalInsts do
          forallTelescope info.type fun parameters _ => do
            if parameters.size != args.size || !info.levelParams.isEmpty || !levels.isEmpty
                then return none
            for parameter in parameters do
              let type ← inferType parameter
              if type.isForall || type.getUsedConstants.any (fun n =>
                  n == `Sail.ConcurrencyInterfaceV1.RegisterRef || n == `ArmFull.RegisterRef) then
                return none
            cache.pending.modify (·.insert root)
            try
              let source := mkAppN (mkConst root) parameters
              let proof ← proveCore cache project source 0
              let expected ← frameType cache.mode project source
              let proof ← checkRequested proof expected
              let type ← mkForallFVars (cache.sectionInsts ++ parameters) expected
              let value ← mkLambdaFVars (cache.sectionInsts ++ parameters) proof
              if value.hasMVar || value.hasSorry
                  then throwError "projection frame: incomplete universal summary"
              let name ← mkFreshUserName (cache.stem.str "_callee")
              if value.hasFVar then
                throwError "projection frame: callee summary for {root} keeps free variables \
                    (prover bug)"
              addDecl (.thmDecl {name,levelParams := [],type,value})
              trace[Kit.projectionFrame] m!"checked universal source frame {root}"
              return some name
            finally
              cache.pending.modify (·.erase root)
        if let some name ← buildSummary then
          cache.summaries.modify (·.insert root name)
          return ← useSummary name
    let proof ← proveCore cache project action depth
    if depth < 35 then trace[Kit.projectionFrame] m!"verify requested depth={depth}"
    let expected ← frameType cache.mode project action
    let proof ← checkRequested proof expected
    if depth < 35 then trace[Kit.projectionFrame] m!"verified depth={depth}"
    let proof ← instantiateMVars proof
    if !proof.hasMVar then cache.actions.modify (·.insert key proof)
    return proof

  private partial def proveCore (cache : Cache) (project action : Expr) (depth : Nat) : MetaM
                    Expr := do
    if depth > 512 then throwError "projection frame: structural budget exhausted at \
        {action.getAppFn.constName?}"
    let action := action.consumeMData.headBeta
    if let .letE _ _ value body _ := action then
      return ← prove cache project (body.instantiate1 value) (depth+1)
    let head := action.getAppFn
    let args := action.getAppArgs
    if cache.mode == .successfulReturns then
      let name := head.constName?.getD .anonymous
      let leaf := if name == .anonymous then "" else name.getString!
      -- A prefix writer followed by a nonreturning tail needs the whole bind
      -- proof, before trying to frame the writer by itself. This syntactic
      -- filter controls search only; proveNever must certify the complete bind.
      let deadTailCandidate :=
        (head.isConstOf `Bind.bind || head.isConstOf `EStateM.bind) &&
          (action.find? fun part => part.isConstOf `ArmFull.Functions.Halt ||
            part.isConstOf `ArmFull.Functions.Halt__1 ||
            part.isConstOf `ArmFull.Functions.EndOfInstruction).isSome
      if action.isLambda || deadTailCandidate || ((`ArmFull.Functions).isPrefixOf name &&
          (leaf == "FailTransaction" || leaf == "FailTransaction__1" ||
           leaf == "EndOfInstruction" || leaf == "Halt" ||
           leaf == "AArch64_TakeException" || leaf == "AArch32_TakeException")) then
        let saved ← saveState
        try
          let never ← proveNever action
          let proof ← mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.never_preserves
            #[project,action,never]
          return ← checkRequested proof (← frameType cache.mode project action)
        catch error =>
          saved.restore
          if !action.isLambda then
            logInfo m!"no-return refinement refused {name}: {error.toMessageData}"
    if (`ArmFull.Functions).isPrefixOf (head.constName?.getD .anonymous) then
      trace[Kit.projectionFrame] m!"source frame enter depth={depth} {head.constName?}"
    if head.isConstOf `Eq.rec && args.size == 6 then
      trace[Kit.projectionFrame] m!"transport enter depth={depth}"
      let minor := args[3]!
      unless ← isDefEq (← inferType action) (← inferType minor) do
        throwError "projection frame: dependent transport changes the action type"
      trace[Kit.projectionFrame] m!"transport type matched depth={depth}"
      let equivalence ← mkAppOptM `eqRec_heq_iff
        #[some (← inferType minor),some args[0]!,some args[1]!,some args[2]!,
          some args[4]!,some minor,some args[5]!,some minor]
      trace[Kit.projectionFrame] m!"transport law bound to exact source arguments depth={depth}"
      let heq ← mkAppM `Iff.mpr #[equivalence, ← mkHEqRefl minor]
      trace[Kit.projectionFrame] m!"transport HEq proof depth={depth}"
      let equation ← mkAppM `eq_of_heq #[heq]
      let equation ← instantiateMVars equation
      if equation.hasMVar then throwError "projection frame: unresolved transport"
      trace[Kit.projectionFrame] m!"transport conversion checked depth={depth}"
      let frame ← prove cache project minor (depth+1)
      let predicate ← withLocalDeclD `sourceAction (← inferType action) fun value => do
        mkLambdaFVars #[value] (← frameType cache.mode project value)
      let equality ← mkCongrArg predicate (← mkEqSymm equation)
      return ← mkEqMP equality frame
    if head.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.readBytes ||
        head.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.readByte then
      let identityTheorem := if head.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.readBytes then
        `Sail.ConcurrencyInterfaceV1.PreSail.readBytes_state else
        `Sail.ConcurrencyInterfaceV1.PreSail.readByte_state
      let identity := mkAppN (mkConst identityTheorem) args
      let proof ← mkAppM (frameLaw cache.mode
                    `IsaWitness.Std.Kit.Core.ObservationFrame.state_identity_preserves)
        #[project,action,identity]
      return proof
    if head.isConstOf `Functor.map || head.isConstOf `EStateM.map then
      let source := args.back!
      let mapping := args[args.size-2]!
      let frame ← prove cache project source (depth+1)
      let target ← frameType cache.mode project action
      let proof ← try
        let proof ← mkAppM (frameLaw cache.mode
                      `IsaWitness.Std.Kit.Core.ObservationFrame.map_preserves)
          #[project,source,mapping,frame]
        unless ← isDefEq (← inferType proof) target do throwError "transformer map"
        pure proof
      catch _ =>
        mkAppM (frameLaw cache.mode `IsaWitness.Std.Kit.Core.ObservationFrame.except_map_preserves)
          #[project,source,mapping,frame]
      unless ← isDefEq (← inferType proof) target do
        throwError "projection frame: map needs an exact transformer law"
      return proof
    if head.isConstOf `ArmFull.SailME.run ||
        head.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run then
      let source := args.back!
      let frame ← prove cache project source (depth+1)
      let proof ← mkAppM (frameLaw cache.mode
                    `IsaWitness.Std.Kit.Core.SourceLoopFrames.early_return_run_preserves)
        #[project,source,frame]
      unless ← isDefEq (← inferType proof) (← frameType cache.mode project action) do
        throwError "projection frame: early-return law does not match source"
      return proof
    if head.isConstOf `liftM || head.isConstOf `MonadLiftT.monadLift || head.isConstOf
        `MonadLift.monadLift ||
        head.isConstOf `ExceptT.lift then
      let source := args.back!
      let frame ← prove cache project source (depth+1)
      let target ← frameType cache.mode project action
      if ← isDefEq (← inferType frame) target then return frame
      let .forallE _ _ result _ ← whnf (← inferType action) |
        throwError "projection frame: lifted action has no state binder"
      let result ← whnf result
      let output ← whnf result.getAppArgs.back!
      unless output.isAppOfArity `Except 2 do
        throwError "projection frame: lift is neither identity nor an exception transformer"
      let proof ← mkAppOptM (frameLaw cache.mode
                    `IsaWitness.Std.Kit.Core.ObservationFrame.except_lift_preserves)
        #[none,some output.getAppArgs[0]!,none,none,none,some project,some source,some frame]
      unless ← isDefEq (← inferType proof) target do
        throwError "projection frame: lift law does not match source"
      return proof
    if head.isConstOf `List.forM && args.size >= 2 then
      let values := args[args.size-2]!
      let body := args.back!
      let .forallE name domain _ info ← whnf (← inferType body) |
        throwError "projection frame: list body has unexpected type"
      let bodyFrame ← withLocalDecl name info domain fun value => do
        mkLambdaFVars #[value] (← prove cache project (mkApp body value) (depth+1))
      let proof ← mkAppM (frameLaw cache.mode
                    `IsaWitness.Std.Kit.Core.SourceLoopFrames.list_forM_preserves)
        #[project,values,body,bodyFrame]
      return proof
    if head.isConstOf `IntRange.forIn'.loop && args.size >= 5 then
      let range := args[args.size-5]!
      let body := args[args.size-4]!
      let value := args[args.size-3]!
      let index := args[args.size-2]!
      let aligned := args.back!
      let bodyFrame ← forallTelescope (← inferType body) fun parameters _ => do
        unless parameters.size == 3 do
          throwError "projection frame: integer range body has unexpected binders"
        mkLambdaFVars parameters (← prove cache project (mkAppN body parameters) (depth+1))
      let target ← frameType cache.mode project action
      let proof ← try
        let proof ← mkAppM (frameLaw cache.mode
                      `IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves)
          #[project,range,body,bodyFrame,value,index,aligned]
        unless ← isDefEq (← inferType proof) target do throwError "transformer range"
        pure proof
      catch _ =>
        mkAppM (frameLaw cache.mode
            `IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_except_preserves)
          #[project,range,body,bodyFrame,value,index,aligned]
      unless ← isDefEq (← inferType proof) target do
        throwError "projection frame: integer range law changed the source loop"
      return proof
    if (head.isConstOf `ArmFull.sailUntilFuelM || head.isConstOf `ArmFull.sailWhileFuelM) &&
        args.size >= 4 then
      let fuel := args[args.size-4]!
      let condition := args[args.size-3]!
      let initial := args[args.size-2]!
      let body := args.back!
      let functionFrame (f : Expr) : MetaM Expr := do
        let .forallE name domain _ info ← whnf (← inferType f) |
          throwError "projection frame: loop callback is not a function"
        withLocalDecl name info domain fun value => do
          mkLambdaFVars #[value] (← prove cache project (mkApp f value) (depth+1))
      let conditionProof ← functionFrame condition
      let bodyProof ← functionFrame body
      let target ← frameType cache.mode project action
      let proof ← try
        let law := if head.isConstOf `ArmFull.sailUntilFuelM then
          `IsaWitness.Std.Kit.Core.SourceLoopFrames.until_preserves else
          `IsaWitness.Std.Kit.Core.SourceLoopFrames.while_preserves
        let proof ← mkAppM (frameLaw cache.mode law)
                      #[project,fuel,condition,initial,body,conditionProof,bodyProof]
        unless ← isDefEq (← inferType proof) target do throwError "except loop"
        pure proof
      catch _ =>
        let law := if head.isConstOf `ArmFull.sailUntilFuelM then
          `IsaWitness.Std.Kit.Core.SourceLoopFrames.until_except_preserves else
          `IsaWitness.Std.Kit.Core.SourceLoopFrames.while_except_preserves
        mkAppM (frameLaw cache.mode law)
            #[project,fuel,condition,initial,body,conditionProof,bodyProof]
      unless ← isDefEq (← inferType proof) target do
        throwError "projection frame: loop law does not match actual source"
      return proof
    if head.isConstOf `ArmFull.sailWhileFuelM then
      throwError "projection frame: while law required; refusing concrete fuel unfolding" 
    -- Read-modify-write of one register: `readReg R >>= fun w => [m >>= fun x =>] writeReg R (g w
    -- x) [>>= k]`. The written value is tied to the value read: the middle action `m` (which must
    -- not use `w`) is framed for the projection AND for `R` itself (by this walker, with `R` as the
    -- projection), then the write is checked on states. The continuation `k` must use neither `w`
    -- nor `x`. Every law is a kernel-checked lemma (`rmw_preserves`) and the reassociation is
    -- checked against the requested action.
    if (head.isConstOf `Bind.bind || head.isConstOf `EStateM.bind) && args.size >= 2 then
      let first := args[args.size-2]!.consumeMData
      let next := args.back!.consumeMData
      let isBind (e : Expr) : Bool :=
        (e.getAppFn.isConstOf `Bind.bind || e.getAppFn.isConstOf `EStateM.bind) && e.getAppNumArgs
            >= 2
      let isWrite (e : Expr) : Bool :=
        (e.getAppFn.isConstOf `ArmFull.writeReg ||
          e.getAppFn.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.writeReg) && e.getAppNumArgs >=
              2
      let isRead := first.getAppFn.isConstOf `ArmFull.readReg ||
        first.getAppFn.isConstOf `Sail.ConcurrencyInterfaceV1.PreSail.readReg
      if isRead && first.getAppNumArgs >= 1 then
        if let .lam wn wty wbody wbi := next then
          let reg := first.getAppArgs.back!
          -- (middle action?, abstracted write value g, continuation?)
          let shape? ← withLocalDecl wn wbi wty fun w => do
            let body := (wbody.instantiate1 w).headBeta
            let splitWrite (e : Expr) : Option (Expr × Option Expr) :=
              let e := e.consumeMData
              if isWrite e then some (e, none)
              else if isBind e then
                let a := e.getAppArgs
                let wr := a[a.size-2]!.consumeMData
                if isWrite wr then some (wr, some a.back!) else none
              else none
            let checkWrite (wr : Expr) : MetaM Bool := do
              let a := wr.getAppArgs
              isDefEq a[a.size-2]! reg
            -- direct write
            if let some (wr, k?) := splitWrite body then
              unless ← checkWrite wr do return none
              if let some k := k? then if k.containsFVar w.fvarId! then return none
              let v := wr.getAppArgs.back!
              return some (none, ← mkLambdaFVars #[w] v, k?)
            -- one middle action, then the write
            unless isBind body do return none
            let ba := body.getAppArgs
            let m := ba[ba.size-2]!
            if m.containsFVar w.fvarId! then return none
            let .lam xn xty xbody xbi := ba.back!.consumeMData | return none
            withLocalDecl xn xbi xty fun x => do
              let rest := (xbody.instantiate1 x).headBeta
              let some (wr, k?) := splitWrite rest | return none
              unless ← checkWrite wr do return none
              if let some k := k? then
                if k.containsFVar w.fvarId! || k.containsFVar x.fvarId! then return none
              let v := wr.getAppArgs.back!
              return some (some m, ← mkLambdaFVars #[w, x] v, k?)
          let stateType := (← whnf (← inferType project)).bindingDomain!
          -- Only when the projection observes `R`: if writing an arbitrary value keeps the
          -- projection definitionally, the generic bind rule already handles the block and this
          -- rule steps aside.
          let observes ← if shape?.isNone then pure false else
            withLocalDecl `s .default stateType fun state => withLocalDecl `v .default wty
                                                               fun v => do
              let write ← mkAppM `ArmFull.writeReg #[reg, v]
              let lhs := mkApp project (← mkAppM `IsaWitness.Std.Kit.Core.ObservationFrame.stateOf
                                            #[mkApp write state])
              let same ← try isDefEq lhs (mkApp project state) catch _ => pure false
              let same ← if same || cache.checkedLeaves.isEmpty then pure same else do
                let wTarget ← frameType cache.mode project write
                return (← ProjectionFrameLeaves.checkedFact? wTarget write
                            cache.checkedLeaves).isSome
              pure !same
          if let some (m?, g, k?) := shape?.filter (fun _ => observes) then
            let target ← frameType cache.mode project action
            let law (n : String) := frameLaw cache.mode
                                      (Name.str `IsaWitness.Std.Kit.Core.ObservationFrame n)
            -- the write premise, on states: `project (stateOf (writeReg R (g (R.get s.regs) [x])
            -- s)) = project s`
            let writeKeeps (xs : Array Expr) (state : Expr) : MetaM Expr := do
              let read ← mkAppM `Sail.ConcurrencyInterfaceV1.RegisterRef.get
                           #[reg, ← mkProjection state `regs]
              let write ← mkAppM `ArmFull.writeReg #[reg, g.beta (#[read] ++ xs)]
              let lhs := mkApp project (← mkAppM `IsaWitness.Std.Kit.Core.ObservationFrame.stateOf
                                            #[mkApp write state])
              let rhs := mkApp project state
              -- default transparency: `.all` can unfold irreducible bit-vector operations
              if ← (try isDefEq lhs rhs catch _ => pure false) then
                mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs)
              else match ← IsaWitness.Std.Kit.Stepping.valueFrameEq? lhs rhs with
                | some proof => pure proof
                | none => match ← writeTacticEq? project lhs rhs with
                  | some proof => pure proof
                  | none => throwError "projection frame: read-modify-write changes the projection"
            -- Seal a write premise as its own theorem, closed over the local context it uses:
            -- checked here at default transparency and by the kernel, so the final `.all` check
            -- sees a constant.
            let sealPremise (hg : Expr) : MetaM Expr := do
              let hg ← instantiateMVars hg
              let lctx ← getLCtx
              let mut used : Array Expr := #[]
              for decl in lctx.getFVars.reverse do
                if hg.containsFVar decl.fvarId! || used.any
                    (fun u => (lctx.get! u.fvarId!).type.containsFVar decl.fvarId!) then
                  used := used.push decl
              let ordered := used.reverse
              let value ← mkLambdaFVars ordered hg
              let type ← inferType value
              let name ← mkFreshUserName (cache.stem.str "_rmw")
              addDecl (.thmDecl {name, levelParams := [], type, value})
              return mkAppN (mkConst name) ordered
            let contFrame (k : Expr) : MetaM Expr := do
              let .forallE kn kd _ ki ← whnf (← inferType k) |
                throwError "projection frame: continuation is not a function"
              withLocalDecl kn ki kd fun value => do
                mkLambdaFVars #[value] (← prove cache project (mkApp k value) (depth+1))
            let proof ← match m? with
              | none =>
                let hg ← sealPremise (← withLocalDecl `s .default stateType fun state => do
                  mkLambdaFVars #[state] (← writeKeeps #[] state))
                match k? with
                | none => mkAppM (law "rmw0_preserves") #[project, reg, g, hg]
                | some k => mkAppM (law "rmw0_bind_preserves")
                              #[project, reg, g, k, hg, ← contFrame k]
              | some m =>
                let regProj ← withLocalDecl `s .default stateType fun state => do
                  mkLambdaFVars #[state] (← mkAppM `Sail.ConcurrencyInterfaceV1.RegisterRef.get
                    #[reg, ← mkProjection state `regs])
                let regCache : Cache := { cache with
                  actions := ← IO.mkRef {}, summaries := ← IO.mkRef {}, pending := ← IO.mkRef {} }
                let hmR ← prove regCache regProj m (depth+1)
                let hmP ← prove cache project m (depth+1)
                let resultType := (← whnfR (← inferType m)).getAppArgs.back!
                let hg ← sealPremise (← withLocalDecl `s .default stateType fun state => do
                  withLocalDecl `x .default resultType fun x => do
                    mkLambdaFVars #[state, x] (← writeKeeps #[x] state))
                match k? with
                | none => mkAppM (law "rmw_preserves") #[project, reg, m, g, hmR, hmP, hg]
                | some k => mkAppM (law "rmw_bind_preserves")
                              #[project, reg, m, g, k, hmR, hmP, hg, ← contFrame k]
            -- the lemma states the source's own shape, so this check is structural
            unless ← isDefEq (← inferType proof) target do
              throwError "projection frame: read-modify-write lemma does not match the requested \
                  action"
            return ← mkExpectedTypeHint proof target
    if (head.isConstOf `Bind.bind || head.isConstOf `EStateM.bind) && args.size >= 2 then
      let first := args[args.size-2]!
      let next := args.back!
      if depth < 35 then trace[Kit.projectionFrame] m!"bind first depth={depth}"
      let firstProof ← prove cache project first (depth+1)
      let .forallE name domain _ info ← whnf (← inferType next) |
        throwError "projection frame: continuation is not a function"
      let restProof ← withLocalDecl name info domain fun value => do
        mkLambdaFVars #[value] (← prove cache project (mkApp next value) (depth+1))
      if depth < 35 then trace[Kit.projectionFrame] m!"bind parts complete depth={depth}"
      let target ← frameType cache.mode project action
      let proof ← try
        let proof ← mkAppM (frameLaw cache.mode
                      `IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves)
          #[project,first,next,firstProof,restProof]
        unless ← isDefEq (← inferType proof) target do throwError "transformer"
        pure proof
      catch _ =>
        mkAppM (frameLaw cache.mode `IsaWitness.Std.Kit.Core.ObservationFrame.except_bind_preserves)
          #[project,first,next,firstProof,restProof]
      if depth < 35 then trace[Kit.projectionFrame] m!"bind lemma built depth={depth}"
      unless ← isDefEq (← inferType proof) (← frameType cache.mode project action) do
        throwError "projection frame: transformer bind needs an exact lowering law"
      return proof
    if (head.isConstOf `ite || head.isConstOf `dite) && args.size == 5 then
      let dependent := head.isConstOf `dite
      -- Reduce only the actual decidability proof. Closed source conditions
      -- choose their checked branch; symbolic conditions still prove both.
      if depth < 18 then trace[Kit.projectionFrame] m!"decision enter depth={depth}"
      let decision ← whnf args[2]!
      if depth < 18 then trace[Kit.projectionFrame] m!"decision reduced depth={depth}"
      if decision.getAppFn.isConstOf `Decidable.isTrue then
        let branch := if dependent then mkApp args[3]! decision.getAppArgs.back! else args[3]!
        return ← prove cache project branch (depth+1)
      if decision.getAppFn.isConstOf `Decidable.isFalse then
        let branch := if dependent then mkApp args[4]! decision.getAppArgs.back! else args[4]!
        return ← prove cache project branch (depth+1)
      let mut proofs := #[]
      for i in [0:2] do
        let proof ← if dependent then
            withLocalDeclD `branch (if i == 0 then args[1]! else mkNot args[1]!) fun h => do
              mkLambdaFVars #[h] (← prove cache project (mkApp args[i+3]! h) (depth+1))
          else prove cache project args[i+3]! (depth+1)
        proofs := proofs.push proof
      let lemma := if dependent then
        `IsaWitness.Std.Kit.Core.ObservationFrame.dite_preserves else
        `IsaWitness.Std.Kit.Core.ObservationFrame.ite_preserves
      return ← mkAppM (frameLaw cache.mode lemma)
                 #[project,args[1]!,args[3]!,args[4]!,proofs[0]!,proofs[1]!]
    -- Only direct result-producing lambdas may close by projection reduction.
    -- Named model calls are explicitly unfolded one head at a time below.
    if action.isLambda then
      let .forallE name stateType _ info ← whnf (← inferType action) |
        throwError "projection frame: missing state"
      let proof ← withLocalDecl name info stateType fun state => do
        let observed ← mkAppM `IsaWitness.Std.Kit.Core.ObservationFrame.stateOf
                         #[mkApp action state]
        let lhs := mkApp project observed
        let rhs := mkApp project state
        let proof ← if ← withTransparency .all (isDefEq lhs rhs) then
            mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
          else match ← IsaWitness.Std.Kit.Stepping.valueFrameEq? lhs rhs with
            | some proof => pure proof
            | none => match ← writeTacticEq? project lhs rhs with
            | some proof => pure proof
            | none => do
              let detail ← withOptions (fun o => o.set `pp.maxDepth (8 : Nat) |>.set `pp.maxSteps
                                                   (600 : Nat)) (ppExpr action)
              throwError "projection frame: source changes or does not expose projection; \
                  action={detail}" 
        mkLambdaFVars #[state] proof
      let proof ← if cache.mode == .successfulReturns then
        mkAppM `IsaWitness.Std.Kit.Core.SuccessFrame.from_all #[project,action,proof]
        else pure proof
      return ← mkExpectedTypeHint proof (← frameType cache.mode project action)
    if let .const name _ := head then
      let segment := name.getString!
      if ((`ArmFull.Functions).isPrefixOf name ||
          (`Sail.ConcurrencyInterfaceV1.PreSail).isPrefixOf name) &&
          (segment.startsWith "match_" || segment.startsWith "_sparseCasesOn") then
        trace[Kit.projectionFrame] m!"matcher expansion enter {name}"
        let expanded ← IsaWitness.Std.Kit.Pilot.PureInterface.expandOwn name action 32
        trace[Kit.projectionFrame] m!"matcher expansion complete {name}"
        if expanded != action then
          let frame ← prove cache project expanded (depth+1)
          let parameters := (← getLCtx).getFVars
          let equationType ← mkForallFVars parameters (← mkEq action expanded)
          let equationProof ← mkLambdaFVars parameters (← mkEqRefl action)
          let equationName ← mkFreshUserName `source_frame_match_equation
          -- addDecl invokes the kernel on the actual rfl source equation.
          -- No Meta defeq search substitutes for this checked bridge.
          addDecl (.thmDecl { name := equationName,
                              levelParams := [], type := equationType, value := equationProof })
          let equation := mkAppN (mkConst equationName) parameters
          let predicate ← withLocalDeclD `sourceAction (← inferType action) fun value => do
            mkLambdaFVars #[value] (← frameType cache.mode project value)
          let equality ← mkCongrArg predicate equation
          return ← mkEqMPR equality frame
    if let .const recursor _ := head then
      if (← getConstInfo recursor) matches .recInfo _ then
        let reduced ← whnfCore action
        if reduced != action then return ← prove cache project reduced (depth+1)
        let target ← frameType cache.mode project action
        let failure ← IO.mkRef (none : Option MessageData)
        let proof? ← splitRecursor? target recursor args fun branchTarget => do
          unless branchTarget.isAppOf (frameName cache.mode) do
            return none
          let branchArgs := branchTarget.getAppArgs
          try
            return some (← prove cache branchArgs[branchArgs.size-2]! branchArgs.back! (depth+1))
          catch error =>
            failure.set (some error.toMessageData)
            return none
        if let some proof := proof? then return proof
        if let some error ← failure.get then
          throwError "{error}"
    if let .const name levels := head then
      if (`ArmFull.Functions).isPrefixOf name then
        if let .defnInfo definition ← getConstInfo name then
          let body := definition.value.instantiateLevelParams definition.levelParams levels
          let expanded := (mkAppN body args).headBeta
          if expanded != action then return ← prove cache project expanded (depth+1)
    if let some unfolded ← unfoldDefinition? action then
      if unfolded != action then return ← prove cache project unfolded (depth+1)
    let reduced ← whnfCore action
    if reduced != action then return ← prove cache project reduced (depth+1)
    throwError "projection frame: unsupported action head={head.constName?} {← ppExpr action}"
end

private def elaborateInput (mode : FrameMode) (name input projection : Syntax) : CommandElabM
          Unit := do
  let name := (← getCurrNamespace) ++ name.getId
  -- `runTermElabM`: the section variables are in scope, so a leaf fact or projection that takes
  -- a section instance (e.g. `[ForArch]`) is synthesized from it; the theorem abstracts the ones
  -- it uses.
  runTermElabM fun sectionVars => do
    let sectionLCtx ← getLCtx
    let sectionLocalInsts ← getLocalInstances
    let sectionInsts ← sectionVars.filterM fun v => do
      return (← v.fvarId!.getDecl).binderInfo.isInstImplicit
    let input ← elabTerm input none
    let projection ← elabTerm projection none
    synthesizeSyntheticMVarsNoPostponing
    let input ← instantiateMVars input
    let _ ← IsaWitness.Std.Kit.Tools.NoReturn.checkedFacts
    let projection ← instantiateMVars projection
    if input.hasMVar || projection.hasMVar then throwError "projection frame: unresolved input"
    lambdaTelescope input fun args action => do
      let root := action.getAppFn.constName?.getD .anonymous
      let environment ← getEnv
      let some index := environment.getModuleIdxFor? root |
        throwError "projection frame: root is not imported from frozen source"
      -- The root is an imported frozen model function, or an imported standard-library definition
      -- (for example a literal suffix of a model function, whose equality to the model is its own
      -- theorem). Either way the generated proof is about the requested action itself and is kernel
      -- checked.
      let rootModule := environment.header.moduleNames[index.toNat]!
      -- In the rewrite layout the v10 `IsaWitness.Std.*` definitions live in ModelIface modules
      -- (ModelDefs, Arch, Core.P) and in Base (e.g. `Prog.run`, in `Base.Interface.FormSchema`);
      -- they are still imported, so the proof stays about the action. The Arch [F] holds the v10
      -- exception definitions (e.g. `lowerUsing32`, `Arch.Interface.Exception.Entry`).
      let stdHome :=
        [`IsaWitness.Std, `IsaWitness.ModelIface, `IsaWitness.Base, `IsaWitness.Arch].any
        (·.isPrefixOf rootModule)
      unless ((`ArmFull.Functions).isPrefixOf root && (`ArmFull.Fn).isPrefixOf rootModule) ||
          ((`IsaWitness.Std).isPrefixOf root && stdHome) do
        throwError "projection frame: expected an imported frozen model action or standard-library \
            suffix" 
      let actions ← IO.mkRef ({} : Std.HashMap Expr Expr)
      let summaries ← IO.mkRef ({} : NameMap Name)
      let pending ← IO.mkRef ({} : NameSet)
      let checkedLeaves ← ProjectionFrameLeaves.checkedFacts (frameName mode)
      let cache : Cache := {actions,summaries,pending,stem := name,mode,checkedLeaves,
                            sectionInsts,sectionLCtx,sectionLocalInsts}
      let proof ← prove cache projection action 0
      let requested ← frameType cache.mode projection action
      unless ← withTransparency .all (isDefEq (← inferType proof) requested) do
        throwError "projection frame: generated proof changed the requested action or projection"
      let proof ← mkExpectedTypeHint proof requested
      let proof ← mkLambdaFVars args proof
      let proof ← mkLambdaFVars sectionVars proof (usedOnly := true)
      let type ← inferType proof
      withTransparency .all (check proof)
      if proof.hasMVar || proof.hasSorry then throwError "projection frame: incomplete proof"
      addDecl (.thmDecl {name,levelParams := [],type,value := proof})
      logInfo m!"source projection frame {name}: checked actual source; \
          mode={if mode == .allResults then "all results" else "successful
              returns"}; no frame premise supplied"

syntax (name := sourceProjectionFrameCmd)
  "source_projection_frame " ident " : " term " using " term : command
@[command_elab sourceProjectionFrameCmd]
def elaborate : CommandElab := fun stx => do
  let `(source_projection_frame $name:ident : $input:term using $projection:term) := stx |
    throwUnsupportedSyntax
  elaborateInput .allResults name input projection
syntax (name := sourceSuccessProjectionFrameCmd)
  "source_success_projection_frame " ident " : " term " using " term : command
@[command_elab sourceSuccessProjectionFrameCmd]
def elaborateSuccess : CommandElab := fun stx => do
  let `(source_success_projection_frame $name:ident : $input:term using $projection:term) := stx |
    throwUnsupportedSyntax
  elaborateInput .successfulReturns name input projection

/-- Alias of `source_projection_frame`, kept for exception-entry suffix users. -/
macro "exception_tail_frame " name:ident " : " input:term " using " projection:term : command =>
  `(source_projection_frame $name : $input using $projection)
/-- Alias of `source_success_projection_frame`, kept for exception-entry suffix users. -/
macro "exception_tail_success_frame " name:ident " : " input:term " using " projection:term :
    command =>
  `(source_success_projection_frame $name : $input using $projection)
end IsaWitness.Std.Kit.Tools.ProjectionFrame
end
