/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import Lean.Meta.WrapInstance
public import Lean.Meta.Tactic.Cases
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import Init.Omega
public import Lean.Util.ShareCommon
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public meta import Lean

public section
meta section
-- CORE: IsaWitness.Std.Kit.Pilot.Driver is meta-level tool code (drive_spec / drive_interface
-- symbolic evaluator and emitters), not a proof about ArmFull; every emitted declaration is
-- kernel-checked. Mechanism role.
open Lean Meta Elab Command Term private def pilotLogWrite (path : System.FilePath) (s : String) :
                                           IO Unit := do IsaWitness.Std.Kit.Pilot.Log.writeFile path
                                                           s
-- D4 (env prototype): build-tool-independent replacements for the per-file EVAL_* environment
-- variables.
register_option pilot.emitWitness : Bool := {
  defValue := true
  descr := "emit the generic choose-free witness companion; false requires an independently \
      kernel-proved canonical public contract" }
register_option pilot.evalOpaqueCallees : String := {
  defValue := ""
  descr := "comma-separated callee names drive_spec keeps opaque (replaces env \
      EVAL_OPAQUE_CALLEES; env still honoured if unset)" }
register_option pilot.contractArgs : String := {
  defValue := ""
  descr := "explicit contract-argument map (dfc1 709e): 'C := (b := term) (b2 := term); C2 := \
      ...'; terms elaborated in the consumer spec's binder scope" }
register_option pilot.keepEvalFacts : Bool := {
  defValue := false
  descr := "fam-heaprows patch: keep spec facts that guided evaluation but are absent from the \
      final proof term (as premises of the emitted theorem; sound: extra premises weaken the \
          statement) instead of refusing (premise_min)" }
register_option pilot.emitTacticHeartbeats : Nat := {
  defValue := 4000
  descr := "v21: heartbeat budget (thousands) for each optional emit tactic (main split/rfl \
      attempt, _frame / _ok corollaries); exhausting it skips that output" }
/-- v21: run an optional tactic under the emit heartbeat budget; any exception (incl. heartbeat
exhaustion) = false. -/
def pilotBudgeted (act : TermElabM Unit) : TermElabM Bool := do
  let hb := pilot.emitTacticHeartbeats.get (← getOptions)
  tryCatchRuntimeEx
    (do Core.withCurrHeartbeats <| withTheReader Core.Context
          (fun c => { c with maxHeartbeats := hb * 1000 }) act; pure true)
    (fun _ => pure false)
register_option pilot.emitSplitMax : Nat := {
  defValue := 32
  descr := "v18: if the evaluated native decision tree has more leaves than this, skip the \
      split-and-rfl emit tactic and state the decision tree directly (still kernel-checked)" }
/-- v18: leaves of an ite/dite/casesOn decision tree (saturating at 100000). -/
partial def nativeLeafCount (e : Expr) : Nat :=
  let f := e.getAppFn
  if (f.isConstOf ``ite || f.isConstOf ``dite) && e.getAppNumArgs ≥ 5 then
    Nat.min 100000 (nativeLeafCount (e.getArg! 3) + nativeLeafCount (e.getArg! 4))
  else if e.isLambda then nativeLeafCount e.bindingBody!
  else 1
register_option pilot.emitCaseEqualities : Bool := {
  defValue := false
  descr := "emit source-to-leaf equalities for each ite/dite native result path, preserving \
      original premises and adding only actual branch guards" }
register_option pilot.rhsLemmas : String := {
  defValue := ""
  descr := "comma-separated definitions (unfolded) / theorems (rewritten) for a post-evaluation \
      simp pass over the emitted RHS, with default simprocs (ground arithmetic), beta and zeta" }
register_option pilot.contracts : String := {
  defValue := ""
  descr := "comma-separated interface-contract theorems (∀ args s premises, f args s = .ok v T); \
      their callee heads are opaque and each call is rewritten by its contract, premises \
          discharged from the fact set (undischarged = refusal)" }
register_option pilot.evalCompositionalNative : Bool := {
  defValue := false
  descr := "compositional native evaluation (replaces env EVAL_COMPOSITIONAL_NATIVE=1; env still \
      honoured)" }

end
@[expose] public section
namespace IsaWitness.Std.Kit.Pilot.Contract
/-- The value of a result (default on error): the value function of an exists-value interface. -/
def resultValue {ε σ α : Type} [Inhabited α] : EStateM.Result ε σ α → α
  | .ok v _ => v
  | .error _ _ => default
/-- The state of a result (ok or error). -/
def resultState {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ t => t
  | .error _ t => t
open Sail.ConcurrencyInterfaceV1 in
/-- decision-tree corollary predicates (descended through ite / dite by the lemmas below) -/
def FrameOK {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type} (s : SequentialState Regs c)
    (r : EStateM.Result ε (SequentialState Regs c) α) : Prop :=
  ∃ v t, r = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events
def ResultOK {ε σ α : Type} (r : EStateM.Result ε σ α) : Prop := ∃ v t, r = .ok v t
open Sail.ConcurrencyInterfaceV1 in
/-- fam-crypto (Driver v12-val): decision-tree corollary with the common ok value exposed. -/
def ValueOK {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type} (s : SequentialState Regs c)
    (V : α)
    (r : EStateM.Result ε (SequentialState Regs c) α) : Prop :=
  ∃ t, r = .ok V t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events
end IsaWitness.Std.Kit.Pilot.Contract
end
meta section
open Lean Meta Elab Command Term

open Lean Meta in
/-- fam-crypto (Driver v12-val): ok-leaf values of a canonical decision tree (ite / dite / ok /
error);
none if some leaf is of another shape or a value mentions a dite-bound hypothesis. -/
partial def pilotTreeOkVals (e0 : Expr) : MetaM (Option (Array Expr)) := do
  let e := (← instantiateMVars e0).headBeta
  let fn := e.getAppFn; let args := e.getAppArgs
  if fn.isConstOf ``ite && args.size == 5 then
    match (← pilotTreeOkVals args[3]!), (← pilotTreeOkVals args[4]!) with
    | some a, some b => return some (a ++ b)
    | _, _ => return none
  else if fn.isConstOf ``dite && args.size == 5 then
    let br (f : Expr) : MetaM (Option (Array Expr)) := do
      match f with
      | .lam n ty body bi => withLocalDecl n bi ty fun h => do
          match (← pilotTreeOkVals (body.instantiate1 h)) with
          | some vs => if vs.any (fun v => v.containsFVar h.fvarId!)
                                             then return none else return some vs
          | none => return none
      | _ => return none
    match (← br args[3]!), (← br args[4]!) with
    | some a, some b => return some (a ++ b)
    | _, _ => return none
  else if fn.isConstOf ``EStateM.Result.ok && args.size == 5 then return some #[args[3]!]
  else if fn.isConstOf ``EStateM.Result.error && args.size == 5 then return some #[]
  else return none
namespace IsaWitness.Std.Kit.Stepping
initialize summaryExt : SimpExtension ←
  registerSimpAttr `step_summary "Kernel-checked callee summaries for the stepping evaluator"
initialize compositionalCalleesRef : IO.Ref (Array Name) ← IO.mkRef #[]
/-- stage-3 witness hypotheses recorded during evaluation: (prop, proof) -/
initialize contractFactsRef : IO.Ref (Array (Expr × Expr)) ← IO.mkRef #[]
structure EvalResult where
  expr : Expr
  proof : Expr
structure Context where
  simp : Simp.Context
  procs : Simp.SimprocsArray
  summaries : SimpTheorems
  opaqueNames : Array Name := #[]
  contractNames : Array Name := #[]
  contractThms : Array Name := #[]
  contractArgs : Array (Name × Array (Name × String)) := #[]
  compositionalNative : Bool := false
  cachedFactCount : Nat := 0
structure Stats where
  steps : Nat := 0
  cache : Std.HashMap Expr EvalResult := {}
  cacheHits : Nat := 0
  deriving Inhabited
abbrev EvalM := ReaderT Context (StateRefT Stats MetaM)

def chain (p q : Expr) : MetaM Expr := do
  if (← IO.getEnv "EVAL_TRACE").isSome then
    pilotLogWrite "logs/driver-chain.txt"
        s!"enter left={p.getAppFn.constName?} right={q.getAppFn.constName?}"
  let result ← Lean.Meta.mkEqTrans p q
  if (← IO.getEnv "EVAL_TRACE").isSome then
    pilotLogWrite "logs/driver-chain.txt" "returned"
  return result

def isState (ty : Expr) : MetaM Bool := do
  return (← whnf ty).isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState

def certified (e out pf : Expr) : EvalM EvalResult := do
  let r ← IsaWitness.Std.Kit.StepEval.certify e { expr := out, proof? := some pf }
  return ⟨out, r.proof?.getD pf⟩

/-- Structural lifting composes certificates already checked at their redexes. -/
def compose (_e out pf : Expr) : EvalM EvalResult := return ⟨out, pf⟩

/-- Keep branch joins shared before abstracting their local assumptions. -/
def sharedCompose (_e out pf : Expr) : EvalM EvalResult := do
  pilotLogWrite "logs/driver-sharing.txt" "sharing compose enter"
  let (out, pf) := ShareCommon.shareCommon (out, pf)
  pilotLogWrite "logs/driver-sharing.txt" "sharing compose returned"
  return ⟨out, pf⟩

def refl (e : Expr) : EvalM EvalResult := return ⟨e, ← mkEqRefl e⟩

/-- Specialize delayed record fields using premises, without evaluating data. -/
def rewriteNativeProfile (e : Expr) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for d in (← getLCtx) do
    unless d.isImplementationDetail do
      if ← isProp d.type then
        thms ← thms.add (.fvar d.fvarId) #[] d.toExpr
        let normalized ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact d.toExpr
        if normalized != d.toExpr then
          thms ← thms.add (.other (← mkFreshUserName `lookupFact)) #[] normalized
        for proj in ← IsaWitness.Std.Kit.StepEval.propFieldProjections d.toExpr do
          thms ← thms.add (.other (← mkFreshUserName `ctxField)) #[] proj
          let pn ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact proj
          if pn != proj then thms ← thms.add (.other (← mkFreshUserName `ctxFieldLookup)) #[] pn
  let ctx ← Simp.mkContext {
    maxSteps := 20000, dsimp := false, beta := false, zeta := false,
    iota := false, proj := false, decide := false }
    #[thms] (← getSimpCongrTheorems)
  let methods := Simp.mkDefaultMethodsCore #[]
  let pre : Simp.Simproc := fun value => do
    let head := value.getAppFn
    if head.isConstOf ``Classical.choose then
      return .done {expr := value}
    if head.isConstOf ``Sail.ConcurrencyInterfaceV1.ChoiceSource.chooseAt then
      return .done {expr := value}
    if head.isConstOf ``GetElem.getElem && value.getAppNumArgs == 8 &&
        (value.getAppArgs[6]!.hasFVar || value.getAppArgs[6]!.hasLooseBVars) then
      return .done {expr := value}
    if let .const n _ := head then
      if let .ctorInfo ci ← getConstInfo n then
        if ci.induct == ``Sail.ConcurrencyInterfaceV1.SequentialState ||
            ci.induct == ``Sail.ConcurrencyInterfaceV1.ChoiceLabel || ci.induct == ``Fin then
          return .done {expr := value}
    methods.pre value
  let (r, _) ← Simp.main e ctx (methods := {methods with pre})
  IsaWitness.Std.Kit.StepEval.certify e r

def normalizeState (e : Expr) : EvalM EvalResult := do
  -- Keep the conditional visible to projectConditional, which projects each
  -- needed field before reducing branches. whnf would hide it in Bool.rec.
  if e.getAppFn.isConstOf ``ite || e.getAppFn.isConstOf ``dite then
    return ← refl e
  let out ← withTransparency .all <| whnf e
  if out == e then return ← refl e
  let pf ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e out)
  certified e out pf

/-- Resolve register-field projections through register writes in one structural pass, each step
definitional:
`Regs.f (R.set v regs)` is `Regs.f regs` when the register `R` leaves field `f`, and is `v` when `R`
writes exactly
field `f`; a projection of a constructor (e.g. `SequentialState.regs (SequentialState.mk ..)`) is
its field. Each
register is probed once per field on a fresh `Regs` (and value). A bounded simp pass peels one layer
at a time and grows
the bound proof of a lookup such as `FeatureImpl[i]!` as it goes, so long chains never reach a fixed
point. -/
def peelRegisterWrites (e : Expr) : MetaM Expr := do
  let skips ← IO.mkRef ({} : Std.HashMap (Name × Expr) Bool)
  let hits ← IO.mkRef ({} : Std.HashMap (Name × Expr) Bool)
  Meta.transform e (post := fun x => do
    let .const fn _ := x.getAppFn | return .continue
    unless x.getAppNumArgs == 1 && fn.getPrefix == `ArmFull.Regs && (← getEnv).isProjectionFn fn do
      return .continue
    let mut r := x.appArg!
    let mut changed := false
    for _ in [0:100000] do
      r := r.consumeMData
      -- a projection of a constructor (e.g. `SequentialState.regs (SequentialState.mk ..)`): take
      -- the field
      if let .const pf _ := r.getAppFn then
        if let some info ← getProjectionFnInfo? pf then
          if r.getAppNumArgs == info.numParams + 1 then
            let c := r.appArg!.consumeMData
            if c.isAppOf info.ctorName then
              if let some field := c.getAppArgs[info.numParams + info.i]? then
                r := field
                changed := true
                continue
      unless r.isAppOf ``Sail.ConcurrencyInterfaceV1.RegisterRef.set && r.getAppNumArgs == 5
          do break
      let args := r.getAppArgs
      let key := (fn, args[2]!)
      let skip ← match (← skips.get)[key]? with
        | some b => pure b
        | none =>
          let b ← tryCatchRuntimeEx
            (withLocalDeclD `probeRegs (← inferType args[4]!)
                                            fun fresh => withTransparency .default do
              isDefEq (mkApp x.getAppFn (mkAppN r.getAppFn (args.set! 4 fresh)))
                  (mkApp x.getAppFn fresh))
            (fun _ => pure false)
          skips.modify (·.insert key b)
          pure b
      unless skip do
        -- `R` writes exactly field `f`: `Regs.f (R.set v regs)` is `v`
        let hit ← match (← hits.get)[key]? with
          | some b => pure b
          | none =>
            let b ← tryCatchRuntimeEx
              (withLocalDeclD `probeRegs (← inferType args[4]!) fun fresh =>
                withLocalDeclD `probeValue args[1]! fun value => withTransparency .default do
                  isDefEq (mkApp x.getAppFn (mkAppN r.getAppFn ((args.set! 4 fresh).set! 3 value)))
                      value)
              (fun _ => pure false)
            hits.modify (·.insert key b)
            pure b
        if hit then return .visit args[3]!
        break
      r := args[4]!
      changed := true
    return if changed then .visit (mkApp x.getAppFn r) else .continue)

/-- Only a returned value is simplified; no pending monadic continuation is in scope. -/
partial def normalizeValue (e : Expr) : EvalM EvalResult := do
  let ty ← inferType e
  if (← isState ty) || (← whnf ty).isForall then return ← refl e
  let c ← read
  unless ty.isAppOf ``BitVec do
    let reducedTy ← whnf ty
    if let .const n _ := reducedTy.getAppFn then
      let dataType : Bool ← if n == ``Nat || n == ``Int || n == ``Bool || n == ``Fin
                              then pure false else do
        if (getStructureInfo? (← getEnv) n).isSome then pure true
        else
          match ← getConstInfo n with
          | .inductInfo info => info.ctors.anyM
                                  fun ctor => return (← getConstInfoCtor ctor).numFields > 0
          | _ => pure false
      if dataType then
        -- Returned records are data. Normalize the fields a caller demands,
        -- rather than spending one paused simp pass on every unused field.
        pilotLogWrite "logs/driver-value-phase.txt"
            s!"record projection enter type={n} head={e.getAppFn.constName?}"
        let r ← IsaWitness.Std.Kit.StepEval.recordProjectionSteps e
        pilotLogWrite "logs/driver-value-phase.txt"
            s!"record projection returned type={n} head={r.expr.getAppFn.constName?}"
        let mut cur := r.expr
        let mut pf := r.proof?.getD (← mkEqRefl e)
        let thms := c.simp.simpTheorems[0]!
        -- Root canonicalization can expose a local fact (e.g. get? -> [i]?).
        -- Reach the root fixed point without traversing record/Option payloads.
        for _ in [0:32] do
          let (root?, _) ← Simp.SimpM.run c.simp {} (Simp.mkDefaultMethodsCore c.procs) do
            Simp.rewrite? cur thms.post thms.erased "record_profile" false
          let some root := root? | do
            -- Only lookup inputs are demanded here. In particular, never walk
            -- an Option constructor's payload or the contents of a map.
            unless cur.getAppFn.isConstOf ``GetElem?.getElem? do return ⟨cur, pf⟩
            let args := cur.getAppArgs
            let mut fnTy ← inferType cur.getAppFn
            let mut changed := false
            for i in [0:args.size] do
              let a := args[i]!
              let .forallE _ aty body _ ← whnf fnTy | break
              fnTy := body.instantiate1 a
              if i + 2 < args.size then continue
              if body.hasLooseBVar 0 then continue
              let aty ← whnf aty
              if aty.isSort || (← isProp a) then continue
              let scalar := aty.isConstOf ``Nat || aty.isConstOf ``Int ||
                aty.isConstOf ``Bool || aty.isAppOf ``BitVec || aty.isAppOf ``Fin
              let ar ← if scalar then normalizeValue a else do
                let r ← IsaWitness.Std.Kit.StepEval.recordProjectionSteps a
                pure ⟨r.expr, r.proof?.getD (← mkEqRefl a)⟩
              if ar.expr == a then continue
              let f ← withLocalDeclD `lookupInput aty fun v =>
                mkLambdaFVars #[v] (mkAppN cur.getAppFn (args.set! i v))
              pf ← chain pf (← mkCongrArg f ar.proof)
              cur := mkAppN cur.getAppFn (args.set! i ar.expr)
              changed := true
              break
            if !changed then return ⟨cur, pf⟩
            continue
          if root.expr == cur then return ⟨cur, pf⟩
          let rp ← match root.proof? with
            | some p => pure p
            | none => mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur root.expr)
          pf ← chain pf rp
          cur := root.expr
        throwError "record root normalization did not reach a fixpoint"
  let peeled ← peelRegisterWrites e
  let mut cur := peeled
  let mut pf ← if peeled == e then mkEqRefl e else mkExpectedTypeHint
                                                     (← mkEqRefl peeled) (← mkEq e peeled)
  -- Each bounded simp pass may rewrite only part of the term (e.g. one `xs[i]!` of many feature
  -- lookups), so iterate while the term changes; a term seen before is a real cycle and fails at
  -- once.
  let mut seen : Std.HashSet Expr := {}
  for _ in [0:512] do
    -- Keep symbolic joins available for projection and continuation sharing.
    -- Reducing their decidable instance here hides them inside Bool.rec.
    let as := cur.getAppArgs
    if (cur.getAppFn.isConstOf ``ite || cur.getAppFn.isConstOf ``dite) && as.size == 5 &&
        (as[1]!.hasFVar || as[1]!.hasLooseBVars) then
      return ← certified e cur pf
    pilotLogWrite "logs/driver-value-phase.txt" s!"scalar simp enter head={cur.getAppFn.constName?}"
    let (r, _) ← IsaWitness.Std.Kit.StepEval.simpSteps cur c.simp c.procs none
                   (some IsaWitness.Std.Kit.StepEval.DemandedProjection.normalize?)
    pilotLogWrite "logs/driver-value-phase.txt"
        s!"scalar simp returned head={r.expr.getAppFn.constName?}"
    let p ← match r.proof? with
      | some p => pure p
      | none => mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur r.expr)
    pf ← chain pf p
    pilotLogWrite "logs/driver-value-phase.txt" "scalar proof chain returned"
    if cur == r.expr then return ← certified e cur pf
    if seen.contains r.expr then
      throwError "value normalization cycles (type {← ppExpr ty}, head \
          {r.expr.getAppFn.constName?})"
    seen := seen.insert cur
    cur := r.expr
  pilotLogWrite "logs/value-fixpoint-type.txt"
    s!"type={← ppExpr ty} originalHead={e.getAppFn.constName?} \
        finalHead={cur.getAppFn.constName?}\n"
  throwError "value normalization did not reach a fixpoint"

def scalarType (ty : Expr) : MetaM Bool := do
  if ty.isConstOf ``Bool || ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isAppOf ``BitVec then
    return true
  let .const n _ := ty.getAppFn | return false
  let .inductInfo info ← getConstInfo n | return false
  for ctor in info.ctors do
    let ci ← getConstInfoCtor ctor
    if ci.numFields != 0 then return false
  return true

def prepareInputs (e : Expr) : EvalM (Option EvalResult) := do
  let .const n _ := e.getAppFn | return none
  unless (`ArmFull.Functions).isPrefixOf n do return none
  let args := e.getAppArgs
  let mut fnTy ← inferType e.getAppFn
  for i in [0:args.size] do
    let a := args[i]!
    let .forallE _ ty b _ ← whnf fnTy | return none
    fnTy := b.instantiate1 a
    if b.hasLooseBVar 0 || !(← scalarType ty) then continue
    let r ← normalizeValue a
    if r.expr == a then continue
    let f ← withLocalDeclD `input ty fun v =>
      mkLambdaFVars #[v] (mkAppN e.getAppFn (args.set! i v))
    return some ⟨mkAppN e.getAppFn (args.set! i r.expr), ← mkCongrArg f r.proof⟩
  return none

def align (e pf : Expr) : MetaM (Expr × Expr) := do
  pilotLogWrite "logs/driver-align.txt"
      s!"infer enter {e.getAppFn.constName?} proof={pf.getAppFn.constName?}"
  let some (_, lhs, rhs) := (← inferType pf).consumeMData.eq? | throwError "expected an equation"
  pilotLogWrite "logs/driver-align.txt" s!"defeq enter {e.getAppFn.constName?}"
  unless ← isDefEq lhs e do throwError "driver equation does not start at input"
  pilotLogWrite "logs/driver-align.txt" "instantiate enter"
  let result := (← instantiateMVars rhs, ← instantiateMVars pf)
  pilotLogWrite "logs/driver-align.txt" "returned"
  return result

/-- A proved native result needs no second traversal before a bind consumes it. -/
partial def isNativeResultTree (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  let f := e.getAppFn
  let as := e.getAppArgs
  if f.isConstOf ``EStateM.Result.ok || f.isConstOf ``EStateM.Result.error then true
  else if (f.isConstOf ``ite || f.isConstOf ``dite) && as.size == 5 then
    let branch (v : Expr) := if f.isConstOf ``dite then
      if v.isLambda then isNativeResultTree v.bindingBody! else false
      else isNativeResultTree v
    branch as[3]! && branch as[4]!
  else false

/-- Count distinct syntax nodes without expanding shared subexpressions. -/
partial def collectNativeNodes (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .forallE _ d b _ | .lam _ d b _ => collectNativeNodes d; collectNativeNodes b
  | .mdata _ b | .proj _ _ b => collectNativeNodes b
  | .letE _ t v b _ => collectNativeNodes t; collectNativeNodes v; collectNativeNodes b
  | .app f a => collectNativeNodes f; collectNativeNodes a
  | _ => pure ()

def delta (e : Expr) : EvalM EvalResult := do
  let r? ← IsaWitness.Std.Kit.StepEval.deltaBeforeStateCore e
  if let some r := r? then
    let some pf := r.proof? | throwError "delta missing proof"
    return ⟨r.expr, pf⟩
  -- A driven callee's native result (e.g. the right side of a `pilot.contracts` equation `f args s
  -- = f_native s args` produced by `drive_interface`) is a definition whose body is a decision tree
  -- of results: unfold it in place (definitional) and let the consuming bind continue on the tree.
  if let some u ← unfoldDefinition? e then
    let u := u.headBeta
    if isNativeResultTree u then
      return ⟨u, ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e u)⟩
  throwError "cannot unfold computation {e.getAppFn}"

def dependentConditional (e : Expr) : MetaM (Option EvalResult) := do
  unless e.getAppFn.isConstOf ``dite do return none
  let args := e.getAppArgs
  if args.size < 5 then return none
  let dec := args[2]!
  if dec.hasFVar || dec.hasMVar || dec.hasLooseBVars then return none
  let yesTy ← mkArrow args[1]! args[0]!
  let noTy ← mkArrow (mkNot args[1]!) args[0]!
  let (out, pf) ← withLocalDeclD `yesBranch yesTy fun y => do
    withLocalDeclD `noBranch noTy fun n => do
      let generic := mkAppN e.getAppFn ((args.extract 0 5).set! 3 y |>.set! 4 n)
      let out ← withTransparency .all <| whnf generic
      let r ← IsaWitness.Std.Kit.StepEval.certify generic { expr := out }
      let some pf := r.proof? | throwError "dependent conditional unchanged"
      return (out.replaceFVars #[y,n] #[args[3]!,args[4]!],
        pf.replaceFVars #[y,n] #[args[3]!,args[4]!])
  let mut out := out
  let mut pf := pf
  for a in args.extract 5 args.size do
    pf ← mkCongrFun pf a
    out := mkApp out a
  return some ⟨out, pf⟩

/-- Decide only what follows from the current hypotheses, with a proof-producing solver. -/
def arithmeticDecision (p : Expr) : MetaM (Option (Bool × Expr)) := do
  -- Omega is optional proof search. Avoid feeding it an execution-history DAG;
  -- keep the existing simplification/branch path for such conditions.
  let mut pending := #[p]
  let mut seen : Std.HashSet Expr := {}
  while !pending.isEmpty do
    let value := pending.back!
    pending := pending.pop
    if seen.contains value then continue
    seen := seen.insert value
    if seen.size > 512 then
      pilotLogWrite "logs/driver-arith-budget.txt"
          "skip: condition exceeds 512 distinct syntax nodes"
      return none
    match value with
    | .app f a => pending := pending.push f |>.push a
    | .forallE _ d b _ | .lam _ d b _ => pending := pending.push d |>.push b
    | .letE _ t v b _ => pending := pending.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => pending := pending.push b
    | _ => pure ()
  let prove (negative : Bool) : MetaM Expr := do
    let assumption := if negative then p else mkNot p
    withLocalDeclD `arithmeticAssumption assumption fun h => do
      let mut facts := [h]
      for decl in (← getLCtx) do
        unless decl.isImplementationDetail do
          if ← isProp decl.type then
            facts := decl.toExpr :: facts
            for proj in ← IsaWitness.Std.Kit.StepEval.propFieldProjections decl.toExpr
                            (instFin := false) do facts := proj :: facts
      let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)
      Lean.Elab.Tactic.Omega.omega facts goal.mvarId! {}
      let prf ← instantiateMVars goal
      if prf.hasMVar then throwError "arithmetic proof incomplete"
      let prf ← mkLambdaFVars #[h] prf
      if negative then pure prf else mkAppM ``Classical.byContradiction #[prf]
  for negative in [false, true] do
    pilotLogWrite "logs/driver-arith.txt"
        s!"enter negative={negative} outerHB={← Lean.getMaxHeartbeats}"
    let result? ← tryCatchRuntimeEx (do
      let prf ← withCurrHeartbeats <|
        withTheReader Core.Context (fun c => {c with maxHeartbeats := 1000000}) <|
          prove negative
      pure (some prf))
      (fun _ => pure none)
    pilotLogWrite "logs/driver-arith.txt"
        s!"returned negative={negative} success={result?.isSome} outerHB={← Lean.getMaxHeartbeats}"
    if let some prf := result? then
      recordExtraModUse (isMeta := false) `Init.Omega
      let decisionType := if negative then mkNot p else p
      let eqProof ← mkAppM ``eq_true #[prf]
      let r ← IsaWitness.Std.Kit.StepEval.certify decisionType
                {expr := mkConst ``True, proof? := some eqProof}
      let prf ← mkOfEqTrue r.proof?.get!
      return some (!negative, prf)
  return none

def conditional (e : Expr) : EvalM (Option EvalResult) := do
  unless e.getAppFn.isConstOf ``ite || e.getAppFn.isConstOf ``dite do return none
  let args := e.getAppArgs
  if args.size < 5 then return none
  if let some r ← IsaWitness.Std.Kit.StepEval.closedIte e then
    return some ⟨r.expr, r.proof?.get!⟩
  if let some r ← dependentConditional e then return some r
  if let some (yes, conditionProof) ← arithmeticDecision args[1]! then
    let lemma := if e.getAppFn.isConstOf ``dite then
        if yes then ``dite_eq_left else ``dite_eq_right
      else if yes then ``ite_eq_left else ``ite_eq_right
    let level ← getLevel args[0]!
    let pf := mkAppN (mkConst lemma [level])
      #[args[1]!,args[2]!,conditionProof,args[0]!,args[3]!,args[4]!]
    let some (_, _, out) := (← inferType pf).consumeMData.eq?
                                 | throwError "conditional arithmetic proof malformed"
    let mut pf := pf
    let mut out := out
    for a in args.extract 5 args.size do
      pf ← mkCongrFun pf a
      out := mkApp out a
    return some ⟨out, pf⟩
  let c ← read
  let yesTy ← if e.getAppFn.isConstOf ``dite then mkArrow args[1]! args[0]! else pure args[0]!
  let noTy ← if e.getAppFn.isConstOf ``dite then mkArrow (mkNot args[1]!) args[0]!
                                                   else pure args[0]!
  let result? ← tryCatchRuntimeEx (do
    pure (some (← withLocalDeclD `yesBranch yesTy fun y => do
    withLocalDeclD `noBranch noTy fun n => do
     IsaWitness.Std.Kit.StepEval.withOpaque #[y,n] do
      let generic := mkAppN e.getAppFn ((args.extract 0 5).set! 3 y |>.set! 4 n)
      let mut cur := generic
      let mut pf ← mkEqRefl generic
      for _ in [0:32] do
        pilotLogWrite "logs/driver-phase.txt" "conditional: simp enter"
        let (r, _) ← withCurrHeartbeats <|
          withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 2000000}) <|
            withOptions (fun o => o.set `maxHeartbeats (2000 : Nat)) <|
              IsaWitness.Std.Kit.StepEval.simpSteps cur c.simp c.procs none
        pilotLogWrite "logs/driver-phase.txt" "conditional: simp returned"
        let p ← match r.proof? with
          | some p => pure p
          | none => mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur r.expr)
        pf ← chain pf p
        if r.expr == cur then break
        cur := r.expr
      let used := (collectFVars {} cur).fvarSet
      if used.contains y.fvarId! && used.contains n.fvarId! &&
          !cur.getAppFn.isConstOf ``ite && !cur.getAppFn.isConstOf ``dite then
        -- An unresolved decision must remain a branch join, rather than a
        -- reduced Bool/Decidable recursor which hides both alternatives.
        cur := generic
        pf ← mkEqRefl generic
      let r ← IsaWitness.Std.Kit.StepEval.certify generic { expr := cur, proof? := some pf }
      pilotLogWrite "logs/driver-phase.txt" "conditional: certified"
      let finalProof := r.proof?.getD pf
      return (cur.replaceFVars #[y,n] #[args[3]!,args[4]!],
        finalProof.replaceFVars #[y,n] #[args[3]!,args[4]!])) ))
    (fun ex => do
      unless ex.isMaxHeartbeat do throw ex
      IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-fallback.txt" fun h =>
        h.putStrLn "Conditional simplification budget exhausted; retaining original condition for \
            exhaustive split."
      pure none)
  let some (out, pf) := result? | return none
  let mut out := out
  let mut pf := pf
  for a in args.extract 5 args.size do
    pf ← mkCongrFun pf a
    out := mkApp out a
  if out == e then return none
  return some ⟨out, pf⟩

/-- Rewrite a dependent recursor major on the fully applied result spine.
Lean's checked congruence theorem transports proof-only dependent arguments;
ordinary congrArg is valid only when the recursor's motive is constant. -/
def rewriteDependentMajor (e : Expr) (majorIndex : Nat)
    (normalized : EvalResult) : MetaM EvalResult := do
  let args := e.getAppArgs
  let .const name _ := e.getAppFn | throwError "recursor head is not constant"
  let .recInfo info ← getConstInfo name | throwError "head is not a recursor"
  let firstMinor := info.getFirstMinorIdx
  let rec abstract (index : Nat) (current xs actual : Array Expr) : MetaM EvalResult := do
    if index < firstMinor + info.numMinors then
      let input := current[index]!
      withLocalDeclD `recursorMinor (← inferType input) fun v =>
        abstract (index + 1) (current.set! index v) (xs.push v) (actual.push input)
    else
      let f := mkAppN e.getAppFn (current.extract 0 majorIndex)
      let spine := current.extract majorIndex current.size
      let some congr ← mkCongrSimp? f (maxArgs? := some spine.size)
        | throwError "dependent recursor has no result-spine congruence theorem"
      unless congr.argKinds.size == spine.size && congr.argKinds[0]! == .eq do
        throwError "dependent recursor major cannot be rewritten by result-spine congruence"
      -- Check the generic theorem with opaque minors and abstract spine inputs.
      -- Applying it later is structural composition, without rechecking an
      -- entire pending monadic continuation or concrete data/state expression.
      let checked ← forallTelescope congr.type fun inputs conclusion => do
        let some (_, lhs, rhs) := conclusion.eq?
          | throwError "dependent congruence conclusion is not an equality"
        let proof := mkAppN congr.proof inputs
        let result ← IsaWitness.Std.Kit.StepEval.certify lhs {expr := rhs, proof? := some proof}
        mkLambdaFVars inputs result.proof?.get!
      let mut inputs := #[]
      for i in [0:spine.size] do
        let original := spine[i]!
        match congr.argKinds[i]! with
        | .fixed => inputs := inputs.push original
        | .eq =>
          let next := if i == 0 then normalized.expr else original
          let proof ← if i == 0 then pure normalized.proof else mkEqRefl original
          inputs := inputs ++ #[original, next, proof]
        | .cast => inputs := inputs.push original
        | .fixedNoParam => pure ()
        | _ => throwError "unsupported dependent recursor congruence argument"
      let proof := mkAppN checked inputs
      let some (_, _, next) := (← inferType proof).eq?
        | throwError "dependent result-spine proof has no equality"
      return ⟨next.replaceFVars xs actual, proof.replaceFVars xs actual⟩
  abstract firstMinor args #[] #[]

/-- Nonrecursive structure eta expansion, adapted from Lean4.35
Lean.Meta.WrapInstance.etaStructExpand? (Apache2.0). It changes no data and
is validated by the same kernel-checked definitional-equality certificates. -/
def constructorEta? (e : Expr) : MetaM (Option Expr) := do
  if (← isConstructorApp? e).isSome then return none
  let ty ← instantiateMVars (← whnf (← inferType e))
  let .const name levels := ty.getAppFn | return none
  let env ← getEnv
  unless isStructure env name && isNonRecStructure env name do return none
  if ← isProp ty then return none
  let info ← getConstInfoInduct name
  let some ctor := info.ctors.head? | return none
  let ci ← getConstInfoCtor ctor
  let params := ty.getAppArgs.shrink ci.numParams
  let structureInfo := getStructureInfo? env name
  let mut result := mkAppN (mkConst ctor levels) params
  for field in [0:ci.numFields] do
    let value := match structureInfo.bind (·.getProjFn? field) with
      | some projection => mkApp (mkAppN (mkConst projection levels) params) e
      | none => mkProj name field e
    result := mkApp result value
  return some result

structure FrameLens where
  project : Expr
  restore : Expr
  selfProof : Expr

/-- The actual generated native state's register-file field is separate from
choice counters, memory and events. The setter is a kernel-checked record update. -/
def nativeRegsLens? (state : Expr) : MetaM (Option FrameLens) := do
  let ty ← inferType state
  unless ← isState ty do return none
  withLocalDeclD `frameState ty fun current => do
    let some expanded ← constructorEta? current | return none
    let .const ctor _ := expanded.getAppFn | return none
    let info ← getConstInfoCtor ctor
    let fields := expanded.getAppArgs
    let registers := fields[info.numParams]!
    let project ← mkLambdaFVars #[current] registers
    let restore ← withLocalDeclD `frameRegisters (← inferType registers) fun replacement =>
      mkLambdaFVars #[replacement, current]
        (mkAppN expanded.getAppFn (fields.set! info.numParams replacement))
    let selfType ← mkEq (mkApp2 restore (mkApp project current) current) current
    let self ← mkExpectedTypeHint (← mkEqRefl current) selfType
    return some ⟨project, restore, ← mkLambdaFVars #[current] self⟩

/-- Normalize the demanded register projection, retaining every other state field. -/
def normalizeRegisters (state : Expr) : MetaM EvalResult := do
  let some lens ← nativeRegsLens? state | return ⟨state, ← mkEqRefl state⟩
  let projected := mkApp lens.project state
  let normalized ← IsaWitness.Std.Kit.StepEval.recordProjectionSteps projected
  if normalized.expr == projected then return ⟨state, ← mkEqRefl state⟩
  let proof := normalized.proof?.getD (← mkExpectedTypeHint
    (← mkEqRefl projected) (← mkEq projected normalized.expr))
  let setter ← withLocalDeclD `registerValue (← inferType normalized.expr) fun value =>
    mkLambdaFVars #[value] (mkApp2 lens.restore value state)
  let restored := mkApp2 lens.restore normalized.expr state
  let equality ← mkEqTrans (← mkEqSymm (mkApp lens.selfProof state))
    (← mkCongrArg setter proof)
  let result ← IsaWitness.Std.Kit.StepEval.certify state {expr := restored, proof? := some equality}
  return ⟨result.expr, result.proof?.getD equality⟩

/-- Optional proof search using exactly the current local facts. The syntax
budget bounds search only; failure retains the ordinary evaluator path. -/
def frameLocalEq? (left right : Expr) : MetaM (Option Expr) := do
  let target ← mkEq left right
  let mut pending := #[target]
  let mut seen : Std.HashSet Expr := {}
  while !pending.isEmpty do
    let e := pending.back!
    pending := pending.pop
    if !seen.contains e then
      seen := seen.insert e
      if seen.size > 512 then return none
      match e with
      | .app f a => pending := pending ++ #[f, a]
      | .lam _ t b _ | .forallE _ t b _ => pending := pending ++ #[t, b]
      | .letE _ t v b _ => pending := pending ++ #[t, v, b]
      | .proj _ _ v | .mdata _ v => pending := pending.push v
      | _ => pure ()
  tryCatchRuntimeEx (do
    let mut thms ← getSimpTheorems
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        let fact := decl.toExpr
        if ← isProp (← inferType fact) then
          thms ← thms.add (.fvar decl.fvarId) #[] fact
          let normalized ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact fact
          if normalized != fact then
            thms ← thms.add (.other (← mkFreshUserName `frameFact)) #[] normalized
          for proj in ← IsaWitness.Std.Kit.StepEval.propFieldProjections fact do
            thms ← thms.add (.other (← mkFreshUserName `frameCtxField)) #[] proj
            let pn ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact proj
            if pn != proj then thms ← thms.add (.other (← mkFreshUserName `frameCtxLookup)) #[] pn
    let context ← Simp.mkContext {maxSteps := 2000, dsimp := true, decide := false}
      #[thms] (← getSimpCongrTheorems)
    let (reduced, _) ← IsaWitness.Std.Kit.StepEval.simpSteps target context
                         #[← Simp.getSimprocs] none
    if reduced.expr.isConstOf ``True then
      if let some proof := reduced.proof? then return some (← mkOfEqTrue proof)
    return none) (fun _ => pure none)

/-- Case-split a goal on a recursor major premise (generalized first when it is not a
variable). `close` must prove every branch target; otherwise nothing is returned. -/
def casesOnRecursorMajor? (target : Expr) (recursor : Name) (args : Array Expr)
    (close : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let .recInfo info ← getConstInfo recursor | return none
  let majorIdx := info.getMajorIdx
  let some major := args[majorIdx]? | return none
  if major.hasLooseBVars then return none
  let ty ← whnf (← inferType major)
  let .const typeName _ := ty.getAppFn | return none
  let .inductInfo indInfo ← getConstInfo typeName | return none
  if indInfo.isRec || indInfo.numIndices != 0 || indInfo.ctors.length > 16 then return none
  let saved ← saveState
  let proof? ← tryCatchRuntimeEx (do
    let goal ← mkFreshExprSyntheticOpaqueMVar target
    let (fvar, splitGoal) ← if major.isFVar then
        pure (major.fvarId!, goal.mvarId!)
      else do
        let mut targets : Array GeneralizeArg := #[{ expr := major }]
        for extra in args.extract (majorIdx+1) args.size do
          if (← inferType extra).find? (· == major) |>.isSome then
            targets := targets.push { expr := extra }
        let (fvars, g) ← goal.mvarId!.generalize targets
        pure (fvars[0]!, g)
    for branch in ← splitGoal.cases fvar do
      branch.mvarId.withContext do
        let branchTarget ← instantiateMVars (← branch.mvarId.getType)
        let some proof ← close branchTarget | throwError "recursor branch remains open"
        unless ← isDefEq (← inferType proof) branchTarget do
          throwError "recursor branch has wrong target"
        branch.mvarId.assign proof
    let proof ← instantiateMVars goal
    if proof.hasMVar then return none
    return some proof) (fun _ => pure none)
  if proof?.isNone then saved.restore
  return proof?

/-- One cheap reduction step: beta/iota/projection (whnfCore), then unfolding a structure
projection function applied to its structure. -/
def valueStep? (e : Expr) : MetaM (Option Expr) := do
  let core ← whnfCore e
  if core != e then return some core
  if let .const name _ := e.getAppFn then
    if let some info ← getProjectionFnInfo? name then
      if e.getAppNumArgs == info.numParams + 1 then
        if let some unfolded ← unfoldDefinition? e then
          let unfolded := unfolded.headBeta
          if unfolded != e then return some unfolded
  return none

/-- Peel a chain of projections (`Expr.proj` or projection-function applications). -/
partial def projectionSpine (e : Expr) : MetaM (Array (Expr → MetaM Expr) × Expr) := do
  match e with
  | .proj typeName index inner =>
    let (rest, core) ← projectionSpine inner
    return (rest.push (fun x => pure (.proj typeName index x)), core)
  | _ =>
    if let .const name _ := e.getAppFn then
      if let some info ← getProjectionFnInfo? name then
        if e.getAppNumArgs == info.numParams + 1 then
          let params := e.getAppArgs.extract 0 info.numParams
          let (rest, core) ← projectionSpine e.appArg!
          return (rest.push (fun x => pure (mkAppN e.getAppFn (params.push x))), core)
    return (#[], e)

partial def valueFrameEq? (lhs rhs : Expr) (depth : Nat := 0) : MetaM (Option Expr) := do
  if depth > 256 then return none
  let lhs := lhs.consumeMData.headBeta
  if ← withReducible (isDefEq lhs rhs) then
    return some (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs))
  let hint (proof : Expr) : MetaM Expr := do mkExpectedTypeHint proof (← mkEq lhs rhs)
  let rhsCore ← whnfCore rhs
  if let some lctor ← isConstructorApp? lhs then
    if let some rctor ← isConstructorApp? rhsCore then
      if lctor.name == rctor.name && lhs.getAppNumArgs == rhsCore.getAppNumArgs
          && lhs.getAppNumArgs == lctor.numParams + lctor.numFields then
        let la := lhs.getAppArgs
        let ra := rhsCore.getAppArgs
        let mut ok := true
        for i in [0:lctor.numParams] do
          unless ← withReducible (isDefEq la[i]! ra[i]!) do ok := false
        if ok then
          let mut proof ← mkEqRefl (mkAppN lhs.getAppFn (la.extract 0 lctor.numParams))
          let mut failed := false
          for i in [lctor.numParams:la.size] do
            let argProof ← if la[i]! == ra[i]! then mkEqRefl la[i]! else
              match ← valueFrameEq? la[i]! ra[i]! (depth+1) with
              | some q => pure q
              | none => do failed := true; mkEqRefl la[i]!
            if failed then break
            proof ← mkCongr proof argProof
          unless failed do return some (← hint proof)
  if let some next ← valueStep? lhs then
    let some proof ← valueFrameEq? next rhs (depth+1) | return none
    return some (← hint proof)
  let (spine, core) ← projectionSpine lhs
  let coreType ← inferType core
  let project ← withLocalDeclD `frameCore coreType fun x => do
    let mut out := x
    for build in spine do out ← build out
    mkLambdaFVars #[x] out
  if spine.size > 0 then
    if let some next ← valueStep? core then
      let some proof ← valueFrameEq? (mkApp project next).headBeta rhs (depth+1) | return none
      return some (← hint proof)
    if let some next ← valueStep? (← spine[0]! core) then
      let mut rebuilt := next
      for build in spine.extract 1 spine.size do rebuilt ← build rebuilt
      if rebuilt != lhs then
        let some proof ← valueFrameEq? rebuilt rhs (depth+1) | return none
        return some (← hint proof)
  let f := core.getAppFn
  let args := core.getAppArgs
  if (f.isConstOf ``ite || f.isConstOf ``dite) && args.size == 5 then
    let mut proofs := #[]
    for branch in [0:2] do
      let condition := if branch == 0 then args[1]! else mkNot args[1]!
      let proof? ← withLocalDeclD `valueBranch condition fun h => do
        let value := if f.isConstOf ``dite then mkApp args[3+branch]! h else args[3+branch]!
        let some proof ← valueFrameEq? (mkApp project value).headBeta rhs (depth+1) | return none
        return some (← mkLambdaFVars #[h] proof)
      let some proof := proof? | return none
      proofs := proofs.push proof
    let lemma := if f.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.value_dite_eq
                                              else ``IsaWitness.Std.Kit.StepRuntime.value_ite_eq
    let proof := mkAppN (mkConst lemma) #[coreType, ← inferType rhs, project, rhs, args[1]!,
                                                        args[2]!,
      args[3]!, args[4]!, proofs[0]!, proofs[1]!]
    return some (← hint proof)
  if let .const recName _ := f then
    if (← getConstInfo recName) matches .recInfo _ then
      let target ← mkEq lhs rhs
      return ← casesOnRecursorMajor? target recName args fun branchTarget => do
        let some (_, left, right) := branchTarget.eq? | return none
        valueFrameEq? left right (depth+1)
  if spine.size > 0 then
   if let some unfolded ← unfoldDefinition? core then
    let unfolded := unfolded.headBeta
    if unfolded != core then
      let some proof ← valueFrameEq? (mkApp project unfolded).headBeta rhs (depth+1) | return none
      return some (← hint proof)
  return none

partial def projectedFrameEq? (project initial current : Expr)
    (depth : Nat := 0) : MetaM (Option Expr) := do
  if depth > 64 then return none
  let expected := (mkApp project initial).headBeta
  let actual := (mkApp project current).headBeta
  if ← isDefEq actual expected then
    return some (← mkExpectedTypeHint (← mkEqRefl expected) (← mkEq actual expected))
  let current := current.consumeMData.headBeta
  let f := current.getAppFn
  let args := current.getAppArgs
  if (f.isConstOf ``ite || f.isConstOf ``dite) && args.size == 5 then
    let mut proofs := #[]
    for branch in [0:2] do
      let condition := if branch == 0 then args[1]! else mkNot args[1]!
      let proof? ← withLocalDeclD `frameBranch condition fun h => do
        let value := if f.isConstOf ``dite then mkApp args[3+branch]! h else args[3+branch]!
        let some proof ← projectedFrameEq? project initial value (depth+1) | return none
        return some (← mkLambdaFVars #[h] proof)
      let some proof := proof? | return none
      proofs := proofs.push proof
    let lemma := if f.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.projected_dite_eq
      else ``IsaWitness.Std.Kit.StepRuntime.projected_ite_eq
    return some (← mkAppM lemma #[project, initial, args[1]!, args[3]!, args[4]!, proofs[0]!,
                            proofs[1]!])
  if let some proof ← valueFrameEq? actual expected (depth+1) then
    return some (← mkExpectedTypeHint proof (← mkEq actual expected))
  let projected ← withTransparency .all <| whnf actual
  if let some proof ← frameLocalEq? projected expected then
    return some (← mkExpectedTypeHint proof (← mkEq actual expected))
  if projected != actual then
    let identity ← withLocalDeclD `frameValue (← inferType expected) fun value =>
      mkLambdaFVars #[value] value
    let some proof ← projectedFrameEq? identity expected projected (depth+1) | return none
    return some (← mkExpectedTypeHint proof (← mkEq actual expected))
  let path : System.FilePath := "logs/driver-projection-unknown.txt"
  let size : UInt64 ← if ← path.pathExists then do pure (← path.metadata).byteSize else pure 0
  if size < 12000 then
    let text ← withOptions (fun options => options.set `pp.maxDepth (4 : Nat) |>.set `pp.maxSteps
                                             (200 : Nat)) do
      pure s!"depth={depth} project={← ppExpr project} expected={← ppExpr expected} \
          actual={← ppExpr actual}\n"
    IsaWitness.Std.Kit.Pilot.Log.append path fun out => out.putStr text
  return none

/-- Infer a frame only from checked native state projections and generic loop
induction. Failure leaves the ordinary unframed path; no invariant is assumed. -/
partial def nativeSuccessFrame? (project initial result : Expr)
    (depth : Nat := 0) : MetaM (Option Expr) := do
  if depth > 256 then return none
  let result := result.consumeMData.headBeta
  let f := result.getAppFn
  let args := result.getAppArgs
  if f.isConstOf ``EStateM.Result.error then return some (mkConst ``True.intro)
  if f.isConstOf ``EStateM.Result.ok then
    return ← projectedFrameEq? project initial args.back! (depth+1)
  if (f.isConstOf ``ite || f.isConstOf ``dite) && args.size == 5 then
    let mut proofs := #[]
    for branch in [0:2] do
      let condition := if branch == 0 then args[1]! else mkNot args[1]!
      let proof? ← withLocalDeclD `frameBranch condition fun h => do
        let value := if f.isConstOf ``dite then mkApp args[3+branch]! h else args[3+branch]!
        let some proof ← nativeSuccessFrame? project initial value (depth+1) | return none
        return some (← mkLambdaFVars #[h] proof)
      let some proof := proof? | return none
      proofs := proofs.push proof
    let lemma := if f.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.successFrame_dite
      else ``IsaWitness.Std.Kit.StepRuntime.successFrame_ite
    return some (← mkAppM lemma #[project, initial, args[1]!, args[3]!, args[4]!, proofs[0]!,
                            proofs[1]!])
  if f.isConstOf ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop && args.size == 7 then
    let body := args[5]!
    let bodyFrame? ← forallTelescopeReducing (← inferType body) fun inputs _ => do
      unless inputs.size == 4 do return none
      let some proof ← nativeSuccessFrame? project inputs[3]! (mkAppN body inputs) (depth+1)
        | return none
      return some (← mkLambdaFVars inputs proof)
    if bodyFrame?.isNone then
      let fixedFrame? ← forallTelescopeReducing (← inferType body) fun inputs _ => do
        unless inputs.size == 4 do return none
        let some proof ← nativeSuccessFrame? project initial (mkAppN body inputs) (depth+1)
          | return none
        return some (← mkLambdaFVars inputs proof)
      let some fixedFrame := fixedFrame? | return none
      let some same ← projectedFrameEq? project initial args[6]! (depth+1) | return none
      return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop_frame_fixed
        #[project, args[3]!, args[4]!, body, initial, args[6]!, fixedFrame, same])
    let some bodyFrame := bodyFrame? | return none
    let some same ← projectedFrameEq? project initial args[6]! (depth+1) | return none
    let frame ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop_frame
      #[project, args[3]!, args[4]!, body, bodyFrame, args[6]!]
    return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.successFrame_trans
      #[project, initial, args[6]!, result, same, frame])
  if f.isConstOf ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop && args.size == 8 then
    let body := args[6]!
    let bodyFrame? ← forallTelescopeReducing (← inferType body) fun inputs _ => do
      unless inputs.size == 4 do return none
      let some proof ← nativeSuccessFrame? project inputs[3]! (mkAppN body inputs) (depth+1)
        | return none
      return some (← mkLambdaFVars inputs proof)
    if bodyFrame?.isNone then
      let fixedFrame? ← forallTelescopeReducing (← inferType body) fun inputs _ => do
        unless inputs.size == 4 do return none
        let some proof ← nativeSuccessFrame? project initial (mkAppN body inputs) (depth+1)
          | return none
        return some (← mkLambdaFVars inputs proof)
      let some fixedFrame := fixedFrame? | return none
      let some same ← projectedFrameEq? project initial args[7]! (depth+1) | return none
      return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop_frame_fixed
        #[project, args[4]!, args[5]!, body, initial, args[7]!, fixedFrame, same])
    let some bodyFrame := bodyFrame? | return none
    let some same ← projectedFrameEq? project initial args[7]! (depth+1) | return none
    let frame ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop_frame
      #[project, args[4]!, args[5]!, body, bodyFrame, args[7]!]
    return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.successFrame_trans
      #[project, initial, args[7]!, result, same, frame])
  if f.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resume && args.size == 6 then
    let some frame ← nativeSuccessFrame? project initial args[5]! (depth+1) | return none
    let continuationFrame? ← forallTelescopeReducing (← inferType args[4]!) fun inputs _ => do
      unless inputs.size == 2 do return none
      let some proof ← nativeSuccessFrame? project inputs[1]!
          (mkAppN args[4]! inputs) (depth+1) | return none
      return some (← mkLambdaFVars inputs proof)
    if continuationFrame?.isNone then
      let fixedFrame? ← forallTelescopeReducing (← inferType args[4]!) fun inputs _ => do
        unless inputs.size == 2 do return none
        let some proof ← nativeSuccessFrame? project initial
            (mkAppN args[4]! inputs) (depth+1) | return none
        return some (← mkLambdaFVars inputs proof)
      let some fixedFrame := fixedFrame? | return none
      return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resume_successFrame_fixed
        #[project, initial, args[4]!, args[5]!, frame, fixedFrame])
    let some continuationFrame := continuationFrame? | return none
    return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resume_successFrame
      #[project, initial, args[4]!, args[5]!, frame, continuationFrame])
  if f.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resumeExcept && args.size == 7 then
    let some frame ← nativeSuccessFrame? project initial args[6]! (depth+1) | return none
    let continuationFrame? ← forallTelescopeReducing (← inferType args[5]!) fun inputs _ => do
      unless inputs.size == 2 do return none
      let some proof ← nativeSuccessFrame? project inputs[1]!
          (mkAppN args[5]! inputs) (depth+1) | return none
      return some (← mkLambdaFVars inputs proof)
    if continuationFrame?.isNone then
      let fixedFrame? ← forallTelescopeReducing (← inferType args[5]!) fun inputs _ => do
        unless inputs.size == 2 do return none
        let some proof ← nativeSuccessFrame? project initial
            (mkAppN args[5]! inputs) (depth+1) | return none
        return some (← mkLambdaFVars inputs proof)
      let some fixedFrame := fixedFrame? | return none
      return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resumeExcept_successFrame_fixed
        #[project, initial, args[5]!, args[6]!, frame, fixedFrame])
    let some continuationFrame := continuationFrame? | return none
    return some (← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resumeExcept_successFrame
      #[project, initial, args[5]!, args[6]!, frame, continuationFrame])
  if let .letE _ _ value body _ := result then
    return ← nativeSuccessFrame? project initial (body.instantiate1 value) (depth+1)
  let core ← whnfCore result
  if core != result then return ← nativeSuccessFrame? project initial core (depth+1)
  if let some unfolded ← unfoldDefinition? result then
    let unfolded := unfolded.headBeta
    if unfolded != result then
      return ← nativeSuccessFrame? project initial unfolded (depth+1)
  let reduced ← whnf result
  if reduced != result then return ← nativeSuccessFrame? project initial reduced (depth+1)
  let discriminator? ← match f with
    | .const name _ => do
      match ← getConstInfo name with
      | .recInfo info => pure (args[info.getMajorIdx]?)
      | _ => pure none
    | _ => pure none
  if let some discriminator := discriminator? then
    if !discriminator.hasLooseBVars then
      let ty ← whnf (← inferType discriminator)
      if let .const typeName _ := ty.getAppFn then
        if let .inductInfo info ← getConstInfo typeName then
          if !info.isRec && info.numIndices == 0 && info.ctors.length <= 16 then
            let saved ← saveState
            let proof? ← tryCatchRuntimeEx (do
              let target ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.SuccessFrame
                             #[project, initial, result]
              let goal ← mkFreshExprSyntheticOpaqueMVar target
              let (major, splitGoal) ← if discriminator.isFVar then
                  pure (discriminator.fvarId!, goal.mvarId!)
                else do
                  let majorIdx := match ← getConstInfo f.constName! with
                    | .recInfo info => info.getMajorIdx
                    | _ => args.size
                  let mut targets : Array GeneralizeArg := #[{ expr := discriminator }]
                  for extra in args.extract (majorIdx+1) args.size do
                    if (← inferType extra).find? (· == discriminator) |>.isSome then
                      targets := targets.push { expr := extra }
                  let (fvars, g) ← goal.mvarId!.generalize targets
                  pure (fvars[0]!, g)
              let branches ← splitGoal.cases major
              for branch in branches do
                branch.mvarId.withContext do
                  let branchTarget ← instantiateMVars (← branch.mvarId.getType)
                  unless branchTarget.isAppOf ``IsaWitness.Std.Kit.StepRuntime.SuccessFrame do
                    throwError "constructor frame branch target is not a frame"
                  let targetArgs := branchTarget.getAppArgs
                  let some proof ← nativeSuccessFrame? targetArgs[targetArgs.size - 3]!
                    targetArgs[targetArgs.size - 2]! targetArgs[targetArgs.size - 1]! (depth+1)
                    | throwError "constructor frame branch remains open"
                  unless ← isDefEq (← inferType proof) (← branch.mvarId.getType) do
                    throwError "constructor frame branch has wrong target"
                  branch.mvarId.assign proof
              let proof ← instantiateMVars goal
              if proof.hasMVar then return none
              return some proof) (fun _ => pure none)
            if proof?.isSome then return proof?
            saved.restore
  let path : System.FilePath := "logs/driver-frame-unknown.txt"
  let size : UInt64 ← if ← path.pathExists then do pure (← path.metadata).byteSize else pure 0
  if size < 4096 then
    IsaWitness.Std.Kit.Pilot.Log.append path fun out =>
      out.putStrLn s!"depth={depth} resultHead={f.constName?} arity={args.size}"
  return none

/- Syntactic residual-call detection; the library traversal preserves DAG sharing. -/
/-- Beta plus structure-projection-of-constructor reduction, bottom-up. -/
def reduceRestored (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let e := e.headBeta
    match e with
    | .proj _ index inner =>
      let inner := inner.headBeta
      if let .const name _ := inner.getAppFn then
        if let some ctor ← isConstructorApp? inner then
          if ctor.name == name then
            if let some field := inner.getAppArgs[ctor.numParams + index]? then
              return .done field
      return .done e
    | _ =>
      if let .const name _ := e.getAppFn then
        if let some info ← getProjectionFnInfo? name then
          if e.getAppNumArgs == info.numParams + 1 then
            let inner := e.appArg!.headBeta
            if let some ctor ← isConstructorApp? inner then
              if let some field := inner.getAppArgs[ctor.numParams + info.i]? then
                return .done (mkAppN field (e.getAppArgs.extract (info.numParams + 1)
                    e.getAppNumArgs))
      return .done e)

/-- Register-file field indices (constructor argument positions) that `result` may write:
arguments of register-file constructor applications that are not the same field projection,
and targets of `RegisterRef.set`. Over-approximation only guides lens choice. -/
def writtenRegFields? (registerCtor : ConstructorVal) (result : Expr) : MetaM
    (Option (Array Nat)) := do
  let mut written : Std.HashSet Nat := {}
  let mut todo : Array Expr := #[result]
  let mut seen : Std.HashSet Expr := {}
  let regsTy := Lean.mkConst registerCtor.induct (registerCtor.levelParams.map mkLevelParam)
  let isSameField (i : Nat) (arg : Expr) : MetaM Bool := do
    match arg.consumeMData with
    | .proj typeName idx _ => pure (typeName == registerCtor.induct && idx + registerCtor.numParams
                                == i)
    | e =>
      if let .const name _ := e.getAppFn then
        if let some info ← getProjectionFnInfo? name then
          return info.ctorName == registerCtor.name && info.i + registerCtor.numParams == i
      pure false
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if seen.size > 400000 then return none
    if e.isAppOf registerCtor.name && e.getAppNumArgs == registerCtor.numParams +
        registerCtor.numFields then
      let args := e.getAppArgs
      for i in [registerCtor.numParams:args.size] do
        unless ← isSameField i args[i]! do written := written.insert i
    if e.isAppOf ``Sail.ConcurrencyInterfaceV1.RegisterRef.set && e.getAppNumArgs ≥ 4 then
      let args := e.getAppArgs
      let probe? ← tryCatchRuntimeEx (withLocalDeclD `probeRegs regsTy fun fresh => do
        let applied ← whnf (mkAppN e.getAppFn ((args.extract 0 4).push fresh))
        unless applied.isAppOf registerCtor.name do return none
        let mut fields := #[]
        for i in [registerCtor.numParams:applied.getAppNumArgs] do
          let arg := applied.getAppArgs[i]!
          unless (← isSameField i arg) && arg.containsFVar fresh.fvarId! do fields := fields.push i
        return some fields) (fun _ => pure none)
      let some fields := probe? | return none
      for i in fields do written := written.insert i
    match e with
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return some (written.toArray.qsort (· < ·))

/-- Lens over every register field except the (possibly) written ones; one frame search,
flat single-record restore. -/
def maskedRegsLens? (state result : Expr) : MetaM (Option (FrameLens × Expr)) := do
  let ty ← inferType state
  withLocalDeclD `maskedFrameState ty fun current => do
    let some expanded ← constructorEta? current | return none
    let .const ctor _ := expanded.getAppFn | return none
    let info ← getConstInfoCtor ctor
    let fields := expanded.getAppArgs
    let registers := fields[info.numParams]!
    let some registerExpanded ← constructorEta? registers | return none
    let .const registerCtor _ := registerExpanded.getAppFn | return none
    let registerInfo ← getConstInfoCtor registerCtor
    let registerFields := registerExpanded.getAppArgs
    let some written ← writtenRegFields? registerInfo result | return none
    if written.isEmpty || written.size * 2 > registerInfo.numFields then return none
    let atState := registerFields.map (·.replaceFVar current state)
    let maskedFields := (List.range registerFields.size).toArray.map fun i =>
      if written.contains i then atState[i]! else registerFields[i]!
    let project ← mkLambdaFVars #[current] (mkAppN registerExpanded.getAppFn maskedFields)
    let regsType ← inferType registers
    let restore ← withLocalDeclD `maskedRegisters regsType fun v => do
      let restoredFields := (List.range registerFields.size).toArray.map fun i =>
        if i < registerInfo.numParams then registerFields[i]!
        else if written.contains i then registerFields[i]!
        else Expr.proj registerInfo.induct (i - registerInfo.numParams) v
      let regs := mkAppN registerExpanded.getAppFn restoredFields
      mkLambdaFVars #[v, current] (mkAppN expanded.getAppFn (fields.set! info.numParams regs))
    let restored := mkApp2 restore (mkApp project current) current
    unless ← isDefEq restored current do return none
    let selfProof ← mkLambdaFVars #[current]
      (← mkExpectedTypeHint (← mkEqRefl current) (← mkEq restored current))
    let some frame ← nativeSuccessFrame? project state result | return none
    pilotLogWrite "logs/driver-masked-frame.txt"
        s!"PROVED_MASKED_REGISTER_FRAME written={written.toList}\n"
    return some (⟨project, restore, selfProof⟩, frame)

/-- Preserve the maximal set of independently proved record fields. Combining
frames preserves each field, while restoration leaves all other data intact. -/
def nativePreservedRegsLens? (state result : Expr) : MetaM (Option (FrameLens × Expr)) := do
  if let some lens ← nativeRegsLens? state then
    if let some frame ← nativeSuccessFrame? lens.project state result then
      return some (lens, frame)
  let ty ← inferType state
  unless ← isState ty do return none
  if let some masked ← maskedRegsLens? state result then return some masked
  withLocalDeclD `fieldFrameState ty fun current => do
    let some expanded ← constructorEta? current | return none
    let .const ctor _ := expanded.getAppFn | return none
    let info ← getConstInfoCtor ctor
    let fields := expanded.getAppArgs
    let registers := fields[info.numParams]!
    let some registerExpanded ← constructorEta? registers | return none
    let .const registerCtor _ := registerExpanded.getAppFn | return none
    let registerInfo ← getConstInfoCtor registerCtor
    let registerFields := registerExpanded.getAppArgs
    let mut combined : Option (FrameLens × Expr) := none
    for i in [registerInfo.numParams:registerFields.size] do
      let value := registerFields[i]!
      let project ← mkLambdaFVars #[current] value
      let some frame ← nativeSuccessFrame? project state result | continue
      let restore ← withLocalDeclD `preservedField (← inferType value) fun replacement => do
        let regs := mkAppN registerExpanded.getAppFn (registerFields.set! i replacement)
        mkLambdaFVars #[replacement, current]
          (mkAppN expanded.getAppFn (fields.set! info.numParams regs))
      let selfType ← mkEq (mkApp2 restore (mkApp project current) current) current
      unless ← isDefEq (mkApp2 restore (mkApp project current) current) current do continue
      let selfProof ← mkLambdaFVars #[current] (← mkExpectedTypeHint (← mkEqRefl current) selfType)
      let lens : FrameLens := ⟨project, restore, selfProof⟩
      match combined with
      | none => combined := some (lens, frame)
      | some (previous, previousFrame) =>
        let valuePair ← mkAppM ``Prod.mk #[mkApp previous.project current, mkApp project current]
        let pairType ← inferType valuePair
        let pairProject ← mkLambdaFVars #[current] valuePair
        let pairRestore ← withLocalDeclD `preservedFields pairType fun pair => do
          let first ← mkAppM ``Prod.fst #[pair]
          let second ← mkAppM ``Prod.snd #[pair]
          mkLambdaFVars #[pair, current]
            (mkApp2 previous.restore first (mkApp2 restore second current))
        let restored := mkApp2 pairRestore (mkApp pairProject current) current
        unless ← isDefEq restored current do continue
        let selfProof ← mkLambdaFVars #[current]
          (← mkExpectedTypeHint (← mkEqRefl current) (← mkEq restored current))
        let pairFrame ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.successFrame_pair
          #[previous.project, project, state, result, previousFrame, frame]
        combined := some (⟨pairProject, pairRestore, selfProof⟩, pairFrame)
    if combined.isSome then
      pilotLogWrite "logs/driver-field-frame.txt" "PROVED_RECORD_FIELD_FRAME\n"
    return combined

/-- A contract may be an explicit caller hypothesis or a global theorem.
The proof expression, rather than a manufactured constant, is applied below. -/
def resolveContract (name : Name) : MetaM (Expr × Expr) := do
  if let some decl := (← getLCtx).findFromUserName? name then
    unless ← isProp decl.type do throwError "pilot.contracts: local {name} is not a proof"
    return (decl.toExpr, decl.type)
  let info ← getConstInfo name
  return (mkConst name, info.type)

/-- Infer unresolved structure parameters from a same-headed existing fact,
then reconstruct the requested structure from checked fact projections.
Known indices may differ only if the constructor proof actually transports. -/
def transportedGhostFact? (target fact : Expr) : MetaM (Option Expr) := do
  let dst ← withTransparency .default (whnf target)
  let src ← withTransparency .default (whnf (← inferType fact))
  let .const name _ := dst.getAppFn | return none
  unless src.getAppFn.isConstOf name do return none
  unless (getStructureInfo? (← getEnv) name).isSome do return none
  let da := dst.getAppArgs
  let sa := src.getAppArgs
  unless da.size == sa.size do return none
  for i in [:da.size] do
    let arg ← instantiateMVars da[i]!
    if arg.hasExprMVar then
      unless ← isDefEq arg sa[i]! do return none
  let target ← instantiateMVars target
  if target.hasExprMVar then return none
  IsaWitness.Std.Kit.Pilot.StructuredFacts.synthesize target (fun _ => pure none) #[fact]

def containsCalleeNative (e : Expr) (names : Array Name) : Bool :=
  !names.isEmpty && e.getUsedConstants.any names.contains

/-- LHS of a contract body and its kind: 0 = `l = r` (full-state), 1 = `∃ t, l = .ok V t ∧ frame`,
2 = `∃ v t, l = .ok v t ∧ frame`. -/
def contractLhs? (body : Expr) : MetaM (Option (Expr × Nat)) := do
  if let some (_, l, _) := body.eq? then return some (l, 0)
  unless body.isAppOfArity ``Exists 2 do return none
  lambdaTelescope body.appArg! fun _ b1 => do
    if b1.isAppOfArity ``And 2 then
      let some (_, l, r) := b1.appFn!.appArg!.eq? | return none
      unless r.isAppOfArity ``EStateM.Result.ok 5 && l.getAppFn.isConst do return none
      return some (l, 1)
    unless b1.isAppOfArity ``Exists 2 do return none
    lambdaTelescope b1.appArg! fun _ b2 => do
      unless b2.isAppOfArity ``And 2 do return none
      let some (_, l, r) := b2.appFn!.appArg!.eq? | return none
      unless r.isAppOfArity ``EStateM.Result.ok 5 && l.getAppFn.isConst do return none
      unless b2.appArg!.isAppOfArity ``And 2 && b2.appArg!.appArg!.isAppOfArity ``And 2 &&
          !b2.appArg!.appArg!.appArg!.isAppOfArity ``And 2 do return none
      return some (l, 2)
partial def peelExists {α} (b : Expr) (k : Expr → MetaM α) : MetaM α :=
  if b.isAppOfArity ``Exists 2 then lambdaTelescope b.appArg! fun _ b' => peelExists b' k else k b
partial def flattenAnd (p : Expr) : Array Expr :=
  if p.isAppOfArity ``And 2 then flattenAnd p.appFn!.appArg! ++ flattenAnd p.appArg! else #[p]
/-- stage-3: LHS of `∃ xs, ... ∧ (call = .ok V t) ∧ ...` -/
def contractLhsGeneral? (body : Expr) : MetaM (Option Expr) := do
  unless body.isAppOfArity ``Exists 2 do return none
  peelExists body fun b => do
    for c in flattenAnd b do
      if let some (_, l, r) := c.eq? then
        if r.isAppOfArity ``EStateM.Result.ok 5 && l.getAppFn.isConst then return some l
    return none
def containsOpaque (e : Expr) (names : Array Name) : Bool :=
  !names.isEmpty && e.getUsedConstants.any names.contains


/-- lever 1: when set, drive_spec also emits the behaviour-level interface lemma under this name. -/
initialize interfaceNameRef : IO.Ref (Option Name) ← IO.mkRef none


/-- Prove a guard in a small, dependency-closed slice of the current path context.
Failure is conservative: an unproved conversion or panic path is refused. -/
initialize nativeClosedGuardProofsRef : IO.Ref (Std.HashSet Expr) ← IO.mkRef {}

def proveClosedNativeGuard (closed : Expr) : MetaM Bool := do
  if closed.hasFVar || closed.hasMVar || closed.hasLooseBVars then return false
  let fail (reason : String) : MetaM Bool := do
    if closed.isAppOf ``Eq && closed.approxDepth < 40 then
      try
        IsaWitness.Std.Kit.Pilot.Log.writeFile "logs/driver-guard-failure.txt"
            s!"reason={reason}\ngoal={closed}\n"
      catch _ => pure ()
    return false
  let mv ← withLCtx {} {} <| mkFreshExprSyntheticOpaqueMVar closed
  -- Generated scalar encoders/projections are small definitional boundaries.
  -- Expose them in both hypotheses and target before matching path bounds.
  let unfolds := closed.getUsedConstants.filter fun n =>
    (`ArmFull.Functions).isPrefixOf n &&
      n.getString!.startsWith "_get_"
  let unfoldIds := unfolds.map mkIdent
  let tactic ← `(tactic| (first | rfl | decide | (intros <;>
    (try solve | simp_all) <;>
    (try simp only [Sail.BitVec.length, $[$unfoldIds:ident],*] at *) <;>
    (try dsimp only at *) <;>
    first | rfl | assumption | (solve | decide) | (solve | simp_all) |
      (solve | simp_all [Sail.Int.toNatChecked] <;> (repeat (first | omega | split))) | omega |
      (solve | apply Int.mul_nonneg <;> first | decide | (solve | simp_all) | omega) |
      (split <;> first | decide | omega))))
  let messages ← Core.getMessageLog
  -- The guard's own heartbeat budget covers the tactic AND the proof re-check (`check`, final
  -- `isDefEq`); the re-check otherwise runs under the enclosing command's budget, which a long
  -- `drive_interface` can exhaust.
  let result ← tryCatchRuntimeEx (withCurrHeartbeats <| withTheReader Core.Context
      (fun c => {c with maxHeartbeats := 20000 * 1000}) <| do
    let remaining ← withTransparency .all <| withLCtx {} {} <| (Lean.Elab.Term.withoutErrToSorry <|
      Lean.Elab.Tactic.run mv.mvarId! (Lean.Elab.Tactic.evalTactic tactic)).run'
    unless remaining.isEmpty do return ← fail s!"remaining goals={remaining.length}"
    let proof ← instantiateMVars mv
    if proof.hasMVar || proof.hasSorry then return ← fail "proof has mvar or sorry"
    withLCtx {} {} <| check proof
    unless ← isDefEq (← inferType proof) closed
                          do return ← fail "proof type mismatch under caller transparency"
    pure true) (fun ex => do
      let message ← ex.toMessageData.toString
      fail message)
  Core.setMessageLog messages
  return result

/-- Definitional width normalization of a guard: beta-reduce, and replace `Sail.BitVec.length (e :
BitVec w)` by its
index `w` whenever `w` is closed (`length` is an `abbrev` for exactly that index). The result is
definitionally equal to
the input, so a proof of it is a proof of the guard; symbolic (non-closed) widths are left
untouched. This removes
dependence on a large operand `e` (e.g. a 31-way register read) that only occurs under `length`. -/
def normalizeGuardWidths (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce e
  Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``Sail.BitVec.length 2 then
      let w := t.getArg! 0
      if !w.hasFVar && !w.hasMVar && !w.hasLooseBVars then return .done w
    return .continue)

def dischargeNativeGuard (goal : Expr) (scope : Array Expr) : MetaM Bool := do
  let goal ← instantiateMVars goal
  if goal.hasLooseBVars || goal.hasMVar then return false
  let goal ← normalizeGuardWidths goal
  if !goal.hasFVar then
    if (← nativeClosedGuardProofsRef.get).contains goal then return true
    if ← proveClosedNativeGuard goal then
      nativeClosedGuardProofsRef.modify (·.insert goal)
      return true
  let lctx ← getLCtx
  let mut used := (collectFVars {} goal).fvarSet
  for scopeValue in scope do
    used := (collectFVars {fvarSet := used} scopeValue).fvarSet
    used := (collectFVars {fvarSet := used} (← inferType scopeValue)).fvarSet
  for _ in [0:8] do
    for decl in lctx do
      if ← isProp decl.type then
        let vars := (collectFVars {} decl.type).fvarSet
        if decl.type.approxDepth < 48 && (vars.isEmpty || vars.toList.any used.contains) then
          used := used.insert decl.fvarId
          for v in vars.toList do used := used.insert v
  let mut changed := true
  while changed do
    changed := false
    for decl in lctx do
      if used.contains decl.fvarId then
        for v in (collectFVars {} decl.type).fvarSet.toList do
          unless used.contains v do used := used.insert v; changed := true
        if let some value := decl.value? then
          for v in (collectFVars {} value).fvarSet.toList do
            unless used.contains v do used := used.insert v; changed := true
  let args := lctx.foldl (init := #[]) fun args decl =>
    if used.contains decl.fvarId then args.push decl.toExpr else args
  let closed ← instantiateMVars (← mkForallFVars args goal)
  if closed.hasFVar || closed.hasMVar then return false
  proveClosedNativeGuard closed

/-- Inspect each expression under its own branch and binder hypotheses.  The memo
key includes the opened scope, so one unreachable occurrence cannot hide another. -/
partial def inspectNativePanic (term : Expr) (scope : Array Expr)
    (seen : IO.Ref (Std.HashSet (Expr × List Expr))) (steps : IO.Ref Nat) : MetaM Unit := do
  let term := term.consumeMData
  let dangers : Array Name := #[`panicCore, `panic, `panicWithPos, `panicWithPosWithDecl,
    `Sail.Int.toNatChecked, `Sail.BitVec.castWidth]
  unless term.getUsedConstants.any dangers.contains do return
  let key := (term, scope.toList)
  if (← seen.get).contains key then return
  seen.modify (·.insert key)
  steps.modify (· + 1)
  if (← steps.get) > 100000 then throwError "panic guard: expression budget exceeded"
  let fn := term.getAppFn
  let args := term.getAppArgs
  let panicNames : Array Name := #[`panicCore, `panic, `panicWithPos, `panicWithPosWithDecl]
  if fn.isConst && panicNames.contains fn.constName! then
    unless ← dischargeNativeGuard (mkConst ``False) scope do
      throwError "panic guard: panic path not proved unreachable: {term}"
    return
  if term.isAppOfArity `Sail.Int.toNatChecked 1 || term.isAppOfArity `Sail.BitVec.castWidth 3 then
    let guard ← if term.isAppOfArity `Sail.Int.toNatChecked 1 then
      mkAppM ``LE.le #[mkIntLit 0,term.appArg!]
      else mkEq (term.getArg! 0) (term.getArg! 1)
    unless ← dischargeNativeGuard guard scope do
      unless ← dischargeNativeGuard (mkConst ``False) scope do
        throwError "panic guard: checked conversion guard not proved on this path: {guard} (raw \
            fvars={guard.hasFVar}, raw mvars={guard.hasMVar})"
  if (fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size >= 5 then
    let condition := args[1]!
    inspectNativePanic condition scope seen steps
    for i in [0:2] do
      let prop := if i == 0 then condition else mkNot condition
      withLocalDeclD `panicPath prop fun hypothesis => do
        let nextScope := scope.push hypothesis
        let branch := args[3 + i]!
        let body := if fn.isConstOf ``dite then mkApp branch hypothesis else branch
        inspectNativePanic (mkAppN body (args.extract 5 args.size)).headBeta nextScope seen steps
    return
  if let .const name _ := fn then
    let isCases := name.isStr && name.getString! == "casesOn"
    let isRec := name.isStr && name.getString! == "rec"
    if isCases || isRec then
      if let .inductInfo info ← getConstInfo name.getPrefix then
        let np := info.numParams
        let nc := info.ctors.length
        if info.numIndices == 0 && !info.isRec && args.size >= np+2+nc then
          let motive := args[np]!
          if motive.isLambda && !motive.bindingBody!.hasLooseBVars then
            let major := if isCases then args[np+1]! else args[np+1+nc]!
            inspectNativePanic major scope seen steps
            let ty ← whnf (← inferType major)
            let levels := ty.getAppFn.constLevels!
            let params := ty.getAppArgs.extract 0 np
            let minors := if isCases then args.extract (np+2) (np+2+nc)
                                            else args.extract (np+1) (np+1+nc)
            let extra := args.extract (np+2+nc) args.size
            for i in [0:nc] do
              let fields := (← getConstInfoCtor info.ctors[i]!).numFields
              let minor := minors[i]!
              forallBoundedTelescope (← inferType minor) fields fun values _ => do
                let ctor := mkAppN (mkConst info.ctors[i]! levels) (params ++ values)
                withLocalDeclD `panicConstructor (← mkEq major ctor) fun hypothesis => do
                  let nextScope := scope ++ values ++ #[hypothesis]
                  inspectNativePanic (mkAppN (mkAppN minor values) extra).headBeta nextScope seen
                      steps
            return
  match term with
  | .lam name type body bi | .forallE name type body bi =>
    inspectNativePanic type scope seen steps
    withLocalDecl name bi type fun value =>
      inspectNativePanic (body.instantiate1 value) (scope.push value) seen steps
  | .letE name type value body _ =>
    inspectNativePanic type scope seen steps
    inspectNativePanic value scope seen steps
    withLetDecl name type value fun scopeValue =>
      inspectNativePanic (body.instantiate1 scopeValue) (scope.push scopeValue) seen steps
  | .app f a => inspectNativePanic f scope seen steps; inspectNativePanic a scope seen steps
  | .proj _ _ value | .mdata _ value => inspectNativePanic value scope seen steps
  | _ => pure ()

def checkNativePanicPaths (term : Expr) : MetaM Unit := do
  nativeClosedGuardProofsRef.set {}
  let seen ← IO.mkRef ({} : Std.HashSet (Expr × List Expr))
  let steps ← IO.mkRef 0
  inspectNativePanic term #[] seen steps

/-- Project a checked source/native equation onto its actual conditional paths.
No success, state-frame or profile fact is invented: each result is the exact
leaf under its own branch hypotheses, with every original premise retained. -/
partial def emitNativeCaseEqualities (base : Name) (source current proof : Expr)
    (binders : Array Expr) (counter : IO.Ref Nat) : MetaM Unit := do
  let current := current.consumeMData.headBeta
  let control? := current.find? fun e =>
    let f := e.getAppFn
    !e.hasLooseBVars && (f.isConstOf ``ite || f.isConstOf ``dite) && e.getAppNumArgs >= 5
  if let some control := control? then
    let fn := control.getAppFn
    let args := control.getAppArgs
    let condition := args[1]!
    for positive in [true, false] do
      let guard := if positive then condition else mkNot condition
      withLocalDeclD (if positive then `caseThen else `caseElse) guard fun h => do
        let theoremName := if fn.isConstOf ``ite then
          (if positive then ``if_pos else ``if_neg)
          else (if positive then ``dif_pos else ``dif_neg)
        let edge ← mkAppOptM theoremName
          #[some condition, some args[2]!, some h, some args[0]!, some args[3]!, some args[4]!]
        let mut edge := edge
        let mut leaf := args[if positive then 3 else 4]!
        if fn.isConstOf ``dite then leaf := mkApp leaf h
        for extra in args.extract 5 args.size do
          edge ← mkCongrFun edge extra
          leaf := mkApp leaf extra
        let mut rules : SimpTheorems := {}
        rules ← rules.add (.other (← mkFreshUserName `caseEdge)) #[] edge
        let context ← Simp.mkContext
                        {maxSteps := 20000, beta := true, zeta := true,
                          decide := false} #[rules] (← getSimpCongrTheorems)
        let (next, _) ← Lean.Meta.simp current context
        if next.expr == current then
          throwError "case equation: dependent conditional could not be projected"
        let lifted := next.proof?.getD (← mkEqRefl current)
        emitNativeCaseEqualities base source next.expr (← mkEqTrans proof lifted)
          (binders.push h) counter
    return
  let index ← counter.get
  counter.set (index + 1)
  let name := base ++ Name.mkSimple s!"case_{index}"
  let type ← mkForallFVars binders (← mkEq source current)
  let value ← mkLambdaFVars binders proof
  addDecl (.thmDecl {name, levelParams := [], type, value})

register_option pilot.refusePanic : Bool := {
  defValue := true
  descr := "refuse a native whose evaluated result still contains a panic leaf (panic! is default \
      in proofs; dfc1 F1)"
}
register_option pilot.refuseSealed : Bool := {
  defValue := false
  descr := "refuse a drive_spec whose native still contains model matcher / model function \
      constants" }

syntax (name := driveCmd) "drive_spec " ident ", " ident " : " term : command
syntax (name := driveInterfaceCmd) "drive_interface " ident ", " ident ", " ident " : " term :
                  command
end IsaWitness.Std.Kit.Stepping

end
