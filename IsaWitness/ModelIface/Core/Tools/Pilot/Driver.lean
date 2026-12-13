/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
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
end
@[expose] public section
namespace IsaWitness.Std.Kit.Pilot.Contract
/-- An exists-value interface is a full-state contract with value `resultValue`. -/
theorem of_exists {ε σ α : Type} [Inhabited α] {r : EStateM.Result ε σ α} {s : σ}
    (h : ∃ v, r = .ok v s) : r = .ok (resultValue r) s := by
  obtain ⟨v, rfl⟩ := h; rfl
open Sail.ConcurrencyInterfaceV1 in
/-- A 3-field existential frame interface is a full-state contract: the value and the unconstrained
fields are
the result's own, and regs / mem / events are the stated ones. -/
theorem of_frame3 {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type} [Inhabited α]
    {r : EStateM.Result ε (SequentialState Regs c) α} {R : Regs} {M : Std.ExtHashMap Nat (BitVec 8)}
    {E : Array Event}
    (h : ∃ v t, r = .ok v t ∧ t.regs = R ∧ t.mem = M ∧ t.events = E) :
    r = .ok (resultValue r) { resultState r with regs := R, mem := M, events := E } := by
  obtain ⟨v, t, rfl, rfl, rfl, rfl⟩ := h; rfl
open Sail.ConcurrencyInterfaceV1 in
/-- Same, value known: `∃ t, r = .ok V t ∧ frame` (the closed-value `_frame` corollary). -/
theorem of_frame3v {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type}
    {r : EStateM.Result ε (SequentialState Regs c) α} {V : α} {R : Regs}
        {M : Std.ExtHashMap Nat (BitVec 8)}
    {E : Array Event}
    (h : ∃ t, r = .ok V t ∧ t.regs = R ∧ t.mem = M ∧ t.events = E) :
    r = .ok V { resultState r with regs := R, mem := M, events := E } := by
  obtain ⟨t, rfl, rfl, rfl, rfl⟩ := h; rfl
open Sail.ConcurrencyInterfaceV1 in
/-- State normalization from (some of) the three field equations (missing ones are passed as rfl).
-/
theorem state_with3 {Regs : Type} {c : ChoiceSource} [Arch] {t : SequentialState Regs c} {R : Regs}
    {M : Std.ExtHashMap Nat (BitVec 8)} {E : Array Event}
    (hr : t.regs = R) (hm : t.mem = M) (he : t.events = E) :
    t = { t with regs := R, mem := M, events := E } := by
  cases hr; cases hm; cases he; rfl
/-- Case split of an equation over a decidable condition (used by the literal-matcher lowering). -/
theorem dite_eq_split {α : Sort u} {c : Prop} [Decidable c] {x : α} {a : c → α} {b : ¬c → α}
    (ha : ∀ h, x = a h) (hb : ∀ h, x = b h) : x = dite c a b := by
  by_cases h : c
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h
open Sail.ConcurrencyInterfaceV1 in
theorem FrameOK.ite {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type}
    {s : SequentialState Regs c} {p : Prop}
    [Decidable p] {x y : EStateM.Result ε (SequentialState Regs c) α}
    (hx : p → FrameOK s x) (hy : ¬p → FrameOK s y) : FrameOK s (if p then x else y) := by
  by_cases h : p
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h
open Sail.ConcurrencyInterfaceV1 in
theorem FrameOK.dite {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type}
    {s : SequentialState Regs c} {p : Prop}
    [Decidable p] {x : p → EStateM.Result ε (SequentialState Regs c) α}
        {y : ¬p → EStateM.Result ε (SequentialState Regs c) α}
    (hx : ∀ h, FrameOK s (x h)) (hy : ∀ h, FrameOK s (y h)) : FrameOK s (dite p x y) := by
  by_cases h : p
  · rw [dif_pos h]; exact hx h
  · rw [dif_neg h]; exact hy h
theorem ResultOK.ite {ε σ α : Type} {p : Prop} [Decidable p] {x y : EStateM.Result ε σ α}
    (hx : p → ResultOK x) (hy : ¬p → ResultOK y) : ResultOK (if p then x else y) := by
  by_cases h : p
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h
theorem ResultOK.dite {ε σ α : Type} {p : Prop} [Decidable p] {x : p → EStateM.Result ε σ α}
    {y : ¬p → EStateM.Result ε σ α}
    (hx : ∀ h, ResultOK (x h)) (hy : ∀ h, ResultOK (y h)) : ResultOK (dite p x y) := by
  by_cases h : p
  · rw [dif_pos h]; exact hx h
  · rw [dif_neg h]; exact hy h
open Sail.ConcurrencyInterfaceV1 in
theorem ValueOK.ite {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type}
    {s : SequentialState Regs c} {V : α} {p : Prop}
    [Decidable p] {x y : EStateM.Result ε (SequentialState Regs c) α}
    (hx : p → ValueOK s V x) (hy : ¬p → ValueOK s V y) : ValueOK s V (if p then x else y) := by
  by_cases h : p
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h
open Sail.ConcurrencyInterfaceV1 in
theorem ValueOK.dite {Regs : Type} {c : ChoiceSource} [Arch] {ε α : Type}
    {s : SequentialState Regs c} {V : α} {p : Prop}
    [Decidable p] {x : p → EStateM.Result ε (SequentialState Regs c) α}
        {y : ¬p → EStateM.Result ε (SequentialState Regs c) α}
    (hx : ∀ h, ValueOK s V (x h)) (hy : ∀ h, ValueOK s V (y h)) : ValueOK s V (dite p x y) := by
  by_cases h : p
  · rw [dif_pos h]; exact hx h
  · rw [dif_neg h]; exact hy h
end IsaWitness.Std.Kit.Pilot.Contract
end
meta section
open Lean Meta Elab Command Term

namespace IsaWitness.Std.Kit.Stepping
/-- stage-3 application: from pf0 : ∃ xs, conj, build a proof of `e = .ok V {t with ...}` (choose
witnesses). -/
partial def applyStage3 (pf0 e : Expr) : MetaM (Option Expr) := do
  let mut cur := pf0
  let mut ty := (← instantiateMVars (← inferType pf0)).headBeta
  while ty.isAppOfArity ``Exists 2 do
    cur ← mkAppM ``Classical.choose_spec #[cur]
    ty := (← instantiateMVars (← inferType cur)).headBeta
    ty ← whnfR ty
  -- flatten with proofs
  let rec go (p pr : Expr) : MetaM (Array (Expr × Expr)) := do
    let original := p
    let p ← withTransparency .default (whnf p)
    let retained := if !original.isAppOfArity ``And 2 && !original.isAppOfArity ``Exists 2 &&
        (p.isAppOfArity ``And 2 || p.isAppOfArity ``Exists 2) then #[(original, pr)] else #[]
    if p.isAppOfArity ``Exists 2 then
      let inner ← mkAppM ``Classical.choose_spec #[pr]
      return retained ++ (← go (← inferType inner) inner)
    if p.isAppOfArity ``And 2 then
      return retained ++ (← go p.appFn!.appArg! (← mkAppM ``And.left #[pr])) ++
                                                     (← go p.appArg! (← mkAppM ``And.right #[pr]))
    else return #[(p, pr)]
  let conjs ← go ty cur
  let mut callEq? : Option (Expr × Expr) := none
  for (c, pr) in conjs do
    if callEq?.isNone then
      if let some (_, l, r) := c.eq? then
        if r.isAppOfArity ``EStateM.Result.ok 5 then
          if ← isDefEq l e then callEq? := some (r, pr)
  let some (r, eqPf) := callEq? | return none
  let T := r.appArg!
  let fieldEq (fld : Name) : MetaM Expr := do
    let lhs ← mkAppM fld #[T]
    for (c, pr) in conjs do
      if let some (_, l, _) := c.eq? then
        if l == lhs || (l.isAppOf fld && (← isDefEq l lhs)) then return pr
    mkEqRefl lhs
  let hr ← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.regs
  let hm ← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.mem
  let he ← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.events
  let stEq ← mkAppM ``IsaWitness.Std.Kit.Pilot.Contract.state_with3 #[hr, hm, he]
  let pf ← mkEqTrans eqPf (← mkCongrArg r.appFn! stEq)
  for (c, pr) in conjs do
    unless pr == eqPf do
      let isField := (← c.eq?.mapM fun (_, l, _) => pure (
        l.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.regs ||
        l.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.mem || l.isAppOf
            ``Sail.ConcurrencyInterfaceV1.SequentialState.events)).getD false
      unless isField do contractFactsRef.modify (·.push
                          (← instantiateMVars c, ← instantiateMVars pr))
  let mut facts := ""
  for (c, _) in conjs do
    facts := facts ++ s!"  {← withOptions (fun o => o.set `pp.maxDepth (6 : Nat)) (ppExpr c)}\n"
  IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-contract-facts.txt"
      fun out => out.putStrLn s!"stage-3 witnesses: conjuncts\n{facts}"
  return some pf
mutual
/-- literal split worker: P m is the matcher application with discriminant m; dn the (normalized)
discriminant. -/
partial def literalSplitGo (P dn : Expr) (lits : Array Expr) (dflt : Name) (j : Nat)
          (hnes : Array Expr) :
    EvalM (Expr × Expr) := do
  if h : j < lits.size then
    let kE := lits[j]
    let cond ← mkEq dn kE
    let rk ← evaluate (mkApp P kE).headBeta
    let (yesN, yesP) ← withLocalDeclD `hlit cond fun hl => do
      let pf ← mkEqTrans (← mkCongrArg P hl) rk.proof
      return (← mkLambdaFVars #[hl] rk.expr, ← mkLambdaFVars #[hl] pf)
    let (noN, noP) ← withLocalDeclD `hne (mkNot cond) fun hn => do
      let (n', p') ← literalSplitGo P dn lits dflt (j + 1) (hnes.push hn)
      return (← mkLambdaFVars #[hn] n', ← mkLambdaFVars #[hn] p')
    -- the split needs no computable test: fall back to the classical instance when synthesis fails
    -- (e.g. Decidable (integer_subrange a 7 0 = 240#8), whose BitVec width 7 - 0 + 1 is unreduced)
    let inst ← try synthInstance (mkApp (mkConst ``Decidable) cond) catch _
                 => mkAppM ``Classical.propDecidable #[cond]
    let native ← mkAppOptM ``dite #[none, cond, inst, yesN, noN]
    let pf ← mkAppOptM ``IsaWitness.Std.Kit.Pilot.Contract.dite_eq_split
               #[none, cond, inst, none, none, none, yesP, noP]
    return (native, pf)
  else
    let eqn ← mkConstWithFreshMVarLevels dflt
    let (ms, _, b) ← forallMetaTelescopeReducing (← inferType eqn)
    let some (_, l, r) := b.eq? | throwError "literal split: default equation malformed"
    -- the equation's LHS is the matcher without the extra (state) arguments
    let target := (mkApp P dn).headBeta
    let la := l.getAppNumArgs
    let tf := target.getAppFn
    let ta := target.getAppArgs
    unless ta.size ≥ la do throwError "literal split: arity"
    unless ← isDefEq l (mkAppN tf (ta.extract 0 la))
               do throwError "literal split: default equation does not match"
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType m)
      let mut done := false
      for hn in hnes do
        if !done then
          if ← isDefEq ty (← inferType hn) then
            m.mvarId!.assign hn; done := true
      unless done do throwError "literal split: overlap hypothesis not available: {← ppExpr ty}"
    let mut pf ← instantiateMVars (mkAppN eqn ms)
    let mut out ← instantiateMVars r
    for a in ta.extract la ta.size do
      pf ← mkCongrFun pf a
      out := mkApp out a
    let nr ← evaluate out.headBeta
    return (nr.expr, ← mkEqTrans pf nr.proof)
partial def finiteMatcherControl (e discriminator : Expr) : EvalM (Option EvalResult) := do
  let rec select : Nat → Array Expr → EvalM (Option (Expr × Nat))
    | 0, _ => pure none
    | fuel+1, excluded => do
      let some (control,width) ← FiniteControl.choose discriminator 4 excluded | return none
      let normalized ← normalizeValue control
      if normalized.expr != control then select fuel (excluded.push control)
      else pure (some (control,width))
  -- env-provider-v3 (E35 wave 2): with no small BitVec free variable, a symbolic small-width BitVec
  -- discriminant (e.g. SCR_EL3.NSE ++ EffectiveSCR_EL3_NS) is itself the finite control; same
  -- cover/split proofs, all values kept.
  let fromDiscriminator : EvalM (Option (Expr × Nat)) := do
    unless discriminator.hasFVar do return none
    let ty ← whnf (← inferType discriminator)
    unless ty.isAppOfArity ``BitVec 1 do return none
    let some width ← Meta.evalNat ty.appArg! |>.run | return none
    if width == 0 || width > 4 then return none
    return some (discriminator, width)
  let chosen ← select ((collectFVars {} discriminator).fvarSet.toList.length+1) #[]
  let chosen ← match chosen with
    | some r => pure (some r)
    | none => fromDiscriminator
  let some (control,width) := chosen | return none
  let (values,_,coverProof) ← FiniteControl.cover width
  let c ← read
  let initial ← get
  let callback := fun (term : Expr) (facts : Array Expr) (state : Stats) => do
    let mut thms := c.simp.simpTheorems[0]!
    for fact in facts do
      thms ← thms.add (.other (← mkFreshUserName `finiteLocal)) #[] fact
    let simp := c.simp.setSimpTheorems #[thms]
    let (result,nextState) ← ((evaluate term).run {c with simp}).run state
    pure (FiniteControl.Result.mk result.expr result.proof nextState)
  let result ← FiniteControl.branches callback e control values 0 (mkApp coverProof control) #[]
                 initial
  set result.state
  return some ⟨result.expr,result.proof⟩

partial def evaluate (e : Expr) : EvalM EvalResult := do
  let c ← read
  let prior ← contractFactsRef.get
  if c.cachedFactCount < prior.size then
    let lctx ← getLCtx
    let inScope (e : Expr) := (collectFVars {} e).fvarIds.all fun id => (lctx.find? id).isSome
    let extras := (prior.extract c.cachedFactCount prior.size).filterMap fun (t, pr) =>
      if inScope t && inScope pr then some pr else none
    let facts ← IsaWitness.Std.Kit.Pilot.StructuredFacts.gather extras
    let mut thms := c.simp.simpTheorems[0]!
    for idx in [:facts.size] do
      thms ← thms.add (.other (Name.mkSimple s!"stage3_fact_{prior.size}_{idx}")) #[] facts[idx]!
    let next := {c with simp := c.simp.setSimpTheorems #[thms], cachedFactCount := prior.size}
    modify fun st => {st with cache := {}}
    return ← withReader (fun _ => next) (evaluate e)
  if let some r := (← get).cache[e]? then
    let context ← getLCtx
    let used := (collectFVars (collectFVars {} r.expr) r.proof).fvarSet
    if used.toList.all (fun id => (context.find? id).isSome) then
      modify fun st => {st with cacheHits := st.cacheHits + 1}
      return r
  let r ← evaluateCore e
  pilotLogWrite "logs/driver-cache.txt" "cache insert enter"
  unless r.expr.hasMVar || r.proof.hasMVar do
    modify fun st => {st with cache := st.cache.insert e r}
  pilotLogWrite "logs/driver-cache.txt" "cache insert returned"
  return r

partial def evaluateCore (e : Expr) : EvalM EvalResult := do
  pilotLogWrite "logs/driver-entry.txt"
      s!"raw head={e.getAppFn.constName?} args={e.getAppNumArgs} mvars={e.hasMVar}"
  let e := (← instantiateMVars e).consumeMData
  modify fun st => { st with steps := st.steps + 1 }
  let n := (← get).steps
  let maxSteps := ((← IO.getEnv "EVAL_MAX_STEPS").getD "100000").toNat!
  if n > maxSteps then throwError "standalone evaluator exceeded {maxSteps} head steps"
  IsaWitness.Std.Kit.Pilot.Log.append "logs/driver.trace.txt" fun h =>
    h.putStrLn s!"head {n}: {e.getAppFn.constName?} args={e.getAppNumArgs}"
  let args := e.getAppArgs
  let fn := e.getAppFn
  if let .const name _ := fn then
    if (← read).opaqueNames.contains name && !(← read).contractNames.contains name
                                                   then return ← refl e
    -- A summary has already certified this native call. Re-entering it under a
    -- new branch context must preserve that boundary, including imported bodies.
    if (← read).compositionalNative && (← compositionalCalleesRef.get).contains name then
      return ← refl e
  if fn.isConstOf ``ite || fn.isConstOf ``dite then
    let msg ← withOptions (fun o => o.set `pp.maxSteps (2000 : Nat)) do
      pure s!"head={n} condition={← ppExpr args[1]!}\n"
    -- v23: append (every condition met), not overwrite
    IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-condition-frontier.txt" (fun h => h.putStr msg)
  if let .mdata _ inner := fn then
    let next := mkAppN inner args
    let nr ← evaluate next
    return ⟨nr.expr, ← mkExpectedTypeHint nr.proof (← mkEq e nr.expr)⟩
  if let some r ← prepareInputs e then
    let nr ← evaluate r.expr
    return ← compose e nr.expr (← chain r.proof nr.proof)
  -- fam-heapv2 v17a: casesOn / rec of a non-recursive, index-free inductive with a SYMBOLIC major:
  -- split into the constructor branches, evaluate each branch under its fields, rebuild the
  -- recursor; proof = the same recursor over the branch proofs.
  if let .const rn rlvls := fn then
    let isCases := rn.isStr && rn.getString! == "casesOn"
    let isRec := rn.isStr && rn.getString! == "rec"
    if isCases || isRec then
      if let .inductInfo ii ← getConstInfo rn.getPrefix then
        let nP := ii.numParams
        let nC := ii.ctors.length
        if ii.numIndices == 0 && !ii.isRec && args.size ≥ nP + 2 + nC then
          let motive := args[nP]!
          if motive.isLambda && !motive.bindingBody!.hasLooseBVars then
            let majIdx := if isCases then nP + 1 else nP + 1 + nC
            let major := args[majIdx]!
            let isCtor (x : Expr) : MetaM Bool := do
              let some name := x.consumeMData.headBeta.getAppFn.constName? | return false
              return (← getEnv).isConstructor name
            let mr ← normalizeValue major
            if !(← isCtor major) && !(← isCtor mr.expr) then
              let params := args.extract 0 nP
              let minors := if isCases then args.extract (nP + 2) (nP + 2 + nC)
                                              else args.extract (nP + 1) (nP + 1 + nC)
              let extra := args.extract (nP + 2 + nC) args.size
              let mkApp' (mot maj : Expr) (ms : Array Expr) : Array Expr :=
                if isCases then params ++ #[mot, maj] ++ ms else params ++ #[mot] ++ ms ++ #[maj]
              let resTy ← inferType e
              let mut vals : Array Expr := #[]
              let mut prfs : Array Expr := #[]
              for i in [0:nC] do
                let nF := (← getConstInfoCtor ii.ctors[i]!).numFields
                let mi := minors[i]!
                let (v, pr) ← forallBoundedTelescope (← inferType mi) nF fun fs _ => do
                  let nr ← evaluate (mkAppN (mkAppN mi fs) extra).headBeta
                  return (← mkLambdaFVars fs nr.expr, ← mkLambdaFVars fs nr.proof)
                vals := vals.push v
                prfs := prfs.push pr
              let majTy ← inferType major
              let newMotive ← withLocalDeclD `caseValue majTy fun w => mkLambdaFVars #[w] resTy
              let native := mkAppN (mkConst rn rlvls) (mkApp' newMotive major vals)
              let proofMotive ← withLocalDeclD `caseValue majTy fun w => do
                let lhs := mkAppN (mkConst rn rlvls) (mkApp' motive w minors ++ extra)
                let rhs := mkAppN (mkConst rn rlvls) (mkApp' newMotive w vals)
                mkLambdaFVars #[w] (← mkEq lhs rhs)
              let pf := mkAppN (mkConst rn (levelZero :: rlvls.tail))
                          (mkApp' proofMotive major prfs)
              pilotLogWrite "logs/driver-symbolic.txt" s!"SYMBOLIC-CASES {rn} ({nC} constructors)\n"
              return ← compose e native pf
  let c ← read
  if fn.isConstOf ``IntRange.forIn' && args.size == 7 then
    let resultType ← whnf (← inferType e)
    if resultType.isAppOfArity ``EStateM.Result 3 then
      let body := args[5]!
      let isExcept ← forallTelescopeReducing (← inferType body) fun _ output => do
        let output ← whnf output
        return output.isAppOfArity ``EStateM.Result 3 &&
          output.getAppArgs[2]!.isAppOfArity ``Except 2
      if let some lens ← nativeRegsLens? args[6]! then
        let initialStats ← get
        let candidate? ← tryCatchRuntimeEx (do
          let (bodyCandidate?, nextStats) ←
              forallTelescopeReducing (← inferType body) fun inputs _ => do
            unless inputs.size == 4 do return (none, initialStats)
            let restored ← reduceRestored (mkApp2 lens.restore (mkApp lens.project args[6]!)
                             inputs[3]!)
            let invocation := mkAppN body (inputs.set! 3 restored)
            let mut thms := c.simp.simpTheorems[0]!
            for input in inputs do
              if ← isProp (← inferType input) then
                thms ← thms.add (.fvar input.fvarId!) #[] input
            let simp := c.simp.setSimpTheorems #[thms]
            let (result, next) ← ((evaluate invocation).run {c with simp}).run initialStats
            let some frame ← nativeSuccessFrame? lens.project args[6]! result.expr
              | return (none, initialStats)
            let (value, proof) := ShareCommon.shareCommon (result.expr, result.proof)
            pure (some (← mkLambdaFVars inputs value,
              ← mkLambdaFVars inputs proof, ← mkLambdaFVars inputs frame), next)
          let some (nativeBody, bodyProof, bodyFrame) := bodyCandidate? | return none
          let lemma := if isExcept
            then ``IsaWitness.Std.Kit.StepRuntime.exceptIntRangeLoop_transport_frame
            else ``IsaWitness.Std.Kit.StepRuntime.intRangeLoop_transport_frame
          let proof ← mkAppM lemma #[lens.project, lens.restore, lens.selfProof,
            args[3]!, args[4]!, body, nativeBody, args[6]!, bodyProof, bodyFrame]
          let (native, proof) ← align e proof
          return some (native, proof, nextStats)) (fun _ => pure none)
        if let some (native, proof, nextStats) := candidate? then
          set nextStats
          pilotLogWrite "logs/driver-invariant-loop.txt" "BODY_FRAME_TRANSPORT_PROVED\n"
          return ← sharedCompose e native proof
      let stats ← get
      let ((nativeBody, bodyProof), nextStats) ←
          forallTelescopeReducing (← inferType body) fun inputs _ => do
        unless inputs.size == 4 do
          throwError "range body binders={inputs.size}: {← ppExpr (← inferType body)}"
        let mut thms := c.simp.simpTheorems[0]!
        for input in inputs do
          if ← isProp (← inferType input) then
            thms ← thms.add (.fvar input.fvarId!) #[] input
        let simp := c.simp.setSimpTheorems #[thms]
        let (result, state) ← ((evaluate (mkAppN body inputs)).run {c with simp}).run stats
        let (value, proof) := ShareCommon.shareCommon (result.expr, result.proof)
        pure ((← mkLambdaFVars inputs value, ← mkLambdaFVars inputs proof), state)
      set nextStats
      let nativeLemma := if isExcept then ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop
        else ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop
      let congrLemma := if isExcept then ``IsaWitness.Std.Kit.StepRuntime.exceptIntRangeLoop_congr
        else ``IsaWitness.Std.Kit.StepRuntime.intRangeLoop_congr
      let native ← mkAppM nativeLemma #[args[3]!, args[4]!, nativeBody, args[6]!]
      let proof ← mkAppM congrLemma
        #[args[3]!, args[4]!, body, nativeBody, args[6]!, bodyProof]
      let (native, proof) ← align e proof
      return ← sharedCompose e native proof
  let discharge : Simp.Discharge := fun p => do
    let preview ← withOptions (fun o => o.set `pp.maxDepth (8 : Nat) |>.set `pp.maxSteps
                                          (2000 : Nat)) do
      pure (toString (← ppExpr p))
    pilotLogWrite "logs/driver-summary-premise.txt" preview
    let shaped? ← tryCatchRuntimeEx (do
      let mut cur := p
      let mut pf ← mkEqRefl p
      for _ in [0:32] do
        let (r, _) ← IsaWitness.Std.Kit.StepEval.simpSteps cur c.simp c.procs none
        let edge ← match r.proof? with
          | some proof => pure proof
          | none => mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur r.expr)
        pf ← chain pf edge
        if r.expr.isConstOf ``True then return some (← mkOfEqTrue pf)
        if r.expr == cur then break
        cur := r.expr
      pure none) (fun _ => pure none)
    if let some pf := shaped? then return some pf
    if let some (true, pf) ← arithmeticDecision p then return some pf
    return none
  if let .const name _ := fn then
    if c.contractNames.contains name && (← isState (← inferType args.back!)) then
      -- direct application (defeq LHS match; the simp index may miss unfolded constants)
      for cn in c.contractThms do
        let (contractProof, contractType) ← resolveContract cn
        let (ms, _, cbody) ← forallMetaTelescopeReducing contractType
        let (l, kind) ← match ← contractLhs? cbody with
          | some x => pure x
          | none => match ← contractLhsGeneral? cbody with
            | some l => pure (l, 3)
            | none => continue
        let isFrame := kind != 0
        let r := match cbody.eq? with | some (_, _, r) => r | none => l
        unless l.getAppFn.isConstOf name do continue
        -- explicit contract arguments (dfc1 709e): assign named binders from the consumer's terms
        if let some (_, binds) := c.contractArgs.find? (·.1 == cn) then
          let bnames ← forallTelescopeReducing contractType
                         fun bs _ => bs.mapM fun b => return (← b.fvarId!.getDecl).userName
          for (bn, src) in binds do
            let some ix := bnames.findIdx?
                             (· == bn) | throwError "pilot.contractArgs: {cn} has no binder {bn}"
            let m := ms[ix]!
            let ty ← instantiateMVars (← inferType m)
            let stx ← match Lean.Parser.runParserCategory (← getEnv) `term src with
              | .ok s => pure s
              | .error err => throwError "pilot.contractArgs: cannot parse {src}: {err}"
            let v ← (Lean.Elab.Term.elabTermEnsuringType stx ty <*
                       Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing).run'
            unless ← isDefEq m v do throwError "pilot.contractArgs: {cn} binder {bn} := {src} does \
                not fit"
          IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-contracts.txt"
              fun out => out.putStrLn s!"ARGS {cn}: {binds.map (·.1)} assigned"
        unless ← isDefEq l e do continue
        let mut ok := true
        for m in ms do
          if ← m.mvarId!.isAssigned then continue
          let ty ← instantiateMVars (← inferType m)
          if ← isProp ty then
            -- (native-1) infer contract parameters absent from the call LHS by matching caller
            -- facts; failed candidates restore the metavariable state; the final application is
            -- kernel checked
            let direct? ← do
              -- (v11, dfc1 2597 (1)) a premise with unassigned contract parameters is a GHOST
              -- match: every matching fact is collected; distinct instantiations > 1 are refused,
              -- never chosen by context order
              let ghost := (← instantiateMVars ty).hasExprMVar
              let mut found : Option Expr := none
              let mut cands : Array (Expr × Expr × Name × Lean.Meta.SavedState) := #[]
              for fact in (← getLCtx) do
                if fact.isImplementationDetail then continue
                unless ← isProp fact.type do continue
                let saved ← Lean.Meta.saveState
                let factProof? ← do
                  if ← try isDefEq ty fact.type catch _ => pure false then
                    pure (some (mkFVar fact.fvarId))
                  else if ghost then
                    saved.restore
                    try transportedGhostFact? ty (mkFVar fact.fvarId) catch _ => pure none
                  else pure none
                if let some proof := factProof? then
                  if !ghost then
                    found := some proof
                    break
                  let inst ← instantiateMVars ty
                  let post ← Lean.Meta.saveState
                  unless cands.any (fun (_, i, _, _) => i == inst) do
                    cands := cands.push (proof, inst, fact.userName, post)
                saved.restore
              if ghost then
                if cands.size > 1 then
                  let desc ← cands.toList.mapM fun (_, i, n, _) => do pure s!"{n} : {← ppExpr i}"
                  pilotLogWrite "logs/driver-ghost.txt"
                      s!"REFUSED {cn}: ambiguous ghost parameter: {desc}"
                  throwError "pilot.contracts: ambiguous ghost parameter in {cn}: {desc}"
                if let some (pf, inst, n, post) := cands[0]? then
                  post.restore
                  pilotLogWrite "logs/driver-ghost.txt" s!"GHOST {cn}: {← ppExpr inst} := {n}"
                  found := some pf
              pure found
            let pf? ← match direct? with
              | some pf => pure (some pf)
              | none => do
                let (pf?, _) ← Simp.SimpM.run c.simp {} (Simp.mkMethods c.procs discharge false)
                                 (discharge ty)
                if pf?.isSome then pure pf? else
                  let lctx ← getLCtx
                  let inScope (e : Expr) := (collectFVars {} e).fvarIds.all
                                               fun id => (lctx.find? id).isSome
                  let extras := (← contractFactsRef.get).filterMap fun (t, pr) =>
                    if inScope t && inScope pr then some pr else none
                  IsaWitness.Std.Kit.Pilot.StructuredFacts.synthesize ty (fun fieldType => do
                    let (fieldProof?, _) ← Simp.SimpM.run c.simp {} (Simp.mkMethods c.procs
                                             discharge false) (discharge fieldType)
                    pure fieldProof?) extras
            match pf? with
            | some pf => m.mvarId!.assign pf
            | none =>
              pilotLogWrite "logs/driver-contract-refused.txt"
                  s!"{cn}: premise not discharged: {← ppExpr ty}"
              ok := false
              break
        if ok then
          let pf0 ← instantiateMVars (mkAppN contractProof ms)
          unless pf0.hasMVar do
            let pf ← if kind == 3 then (do
                let some p ← applyStage3 pf0 e
                               | throwError "stage-3 contract {cn}: no call equation matched"
                pure p)
              else if kind == 2 then mkAppM ``IsaWitness.Std.Kit.Pilot.Contract.of_frame3 #[pf0]
              else if kind == 1 then mkAppM ``IsaWitness.Std.Kit.Pilot.Contract.of_frame3v #[pf0]
                                       else pure pf0
            let rhs ← if isFrame then (do
                let some (_, _, fr) := (← instantiateMVars (← inferType pf)).eq?
                                                                | throwError "of_frame3 malformed"
                pure fr) else instantiateMVars r
            IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-contracts.txt"
                fun out => out.putStrLn s!"APPLIED {cn} at {name}"
            let nr ← evaluate rhs
            return ← compose e nr.expr (← chain pf nr.proof)
      let stringArgs := e.getAppArgs.filterMap fun arg =>
        match arg with
        | .lit (.strVal value) => some value
        | _ => none
      throwError "interface contract for {name} did not apply at this call (literal string \
          arguments={stringArgs}; premise not discharged; logs/driver-contract-refused.txt)"
  let (callee?, _) ← Simp.SimpM.run c.simp {} (Simp.mkMethods c.procs discharge false) do
    Simp.rewrite? e c.summaries.post c.summaries.erased "step_summary" false
  if let some r := callee? then
    let pf ← match r.proof? with
      | some pf => pure pf
      | none => mkExpectedTypeHint (← mkEqRefl e) (← mkEq e r.expr)
    if c.compositionalNative then
      if let .const name _ := r.expr.getAppFn then
        let declared ← getConstInfo name
        let imported := (← getEnv).isImportedConst name
        let definition := match declared with
          | .defnInfo _ | .opaqueInfo _ => true
          -- Module interfaces hide unexposed bodies behind an axiom-shaped
          -- header. The checked source equation supplies this call boundary;
          -- retaining it introduces neither a result assumption nor an axiom.
          | .axiomInfo _ => imported
          | _ => false
        let resultType ← whnf (← inferType r.expr)
        let flat ← if r.expr.isAppOf ``EStateM.Result.ok then pure true else do
          match ← IsaWitness.Std.Kit.StepEval.deltaBeforeStateCore r.expr with
          | some unfolded => pure ((← whnfCore unfolded.expr.headBeta).isAppOf ``EStateM.Result.ok)
          | none => pure false
        if definition && !flat && resultType.isAppOfArity ``EStateM.Result 3 then
          compositionalCalleesRef.modify fun names => if names.contains name
                                                        then names else names.push name
          IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-compositional-callees.txt" fun out =>
            out.putStrLn s!"source={fn.constName?} native={name} \
                summary_proof_constants={pf.getUsedConstants.toList}"
          return ← sharedCompose e r.expr pf
    if isNativeResultTree r.expr then return ⟨r.expr, pf⟩
    if let some unfolded ← IsaWitness.Std.Kit.StepEval.deltaBeforeStateCore r.expr then
      let native := unfolded.expr.headBeta
      if isNativeResultTree native then
        let edge ← mkExpectedTypeHint unfolded.proof?.get! (← mkEq r.expr native)
        return ⟨native, ← chain pf edge⟩
    let nr ← evaluate r.expr
    return ← compose e nr.expr (← chain pf nr.proof)
  if let some r ← conditional e then
    let nr ← evaluate r.expr
    return ← compose e nr.expr (← chain r.proof nr.proof)
  if (fn.isConstOf ``ite || fn.isConstOf ``dite) && (args.size == 6 || args.size == 5) then
    let c ← read
    let p := args[1]!
    let mut branchNatives := #[]
    let mut branchProofs := #[]
    for i in [0:2] do
      pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: entering"
      let ht ← if i == 0 then pure p else pure (mkNot p)
      let st ← get
      let ((v, pf), st') ← withLocalDeclD `branchCondition ht fun h => do
        let mut thms := c.simp.simpTheorems[0]!
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: adding hypothesis"
        thms ← thms.add (.fvar h.fvarId!) #[] h
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: hypothesis added"
        let simp := c.simp.setSimpTheorems #[thms]
        let branch := if fn.isConstOf ``dite then mkApp args[3 + i]! h else args[3 + i]!
        let input := if args.size == 6 then mkApp branch args[5]! else branch
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: calling evaluator"
        let (r, st') ← ((evaluate input).run {c with simp}).run st
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: evaluated"
        let (value, proof) := ShareCommon.shareCommon (r.expr, r.proof)
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: abstracting"
        let closed := (← mkLambdaFVars #[h] value, ← mkLambdaFVars #[h] proof)
        pilotLogWrite "logs/driver-phase.txt" s!"split branch {i}: sharing"
        return (ShareCommon.shareCommon closed, st')
      set st'
      branchNatives := branchNatives.push v
      branchProofs := branchProofs.push pf
    let lemma := if args.size == 6 then
        if fn.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.split_dite
                                      else ``IsaWitness.Std.Kit.StepRuntime.split_ite
      else if fn.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.split_value_dite
                                         else ``IsaWitness.Std.Kit.StepRuntime.split_value_ite
    let inputs ← if args.size == 6 then do
        let .forallE _ inputTy outputTy _ ← whnf args[0]!
                                              | throwError "conditional branch is not a function"
        pure #[inputTy, outputTy.instantiate1 args[5]!, p, args[2]!, args[3]!, args[4]!, args[5]!]
      else pure #[args[0]!, p, args[2]!, args[3]!, args[4]!]
    let pf := mkAppN (mkConst lemma) (inputs ++ #[branchNatives[0]!, branchNatives[1]!,
      branchProofs[0]!, branchProofs[1]!])
    pilotLogWrite "logs/driver-phase.txt" "split: aligning proof"
    let (out, pf) ← align e pf
    pilotLogWrite "logs/driver-phase.txt" "split: certifying"
    if branchNatives[0]!.isLambda && branchNatives[1]!.isLambda then
      let left := branchNatives[0]!.bindingBody!
      let right := branchNatives[1]!.bindingBody!
      if !left.hasLooseBVars && !right.hasLooseBVars && left == right then
        let mergeProof := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.merge_dite)
          #[← inferType left, p, args[2]!, left]
        return ← sharedCompose e left (← chain pf mergeProof)
      let la := left.getAppArgs
      let ra := right.getAppArgs
      if left.getAppFn.isConstOf ``EStateM.Result.ok &&
          right.getAppFn.isConstOf ``EStateM.Result.ok &&
          la.size == 5 && ra.size == 5 then
        let .lam ln lt _ li := branchNatives[0]! | unreachable!
        let .lam rn rt _ ri := branchNatives[1]! | unreachable!
        let values := #[la[0]!,la[1]!,la[2]!,p,args[2]!,
            .lam ln lt la[3]! li, .lam rn rt ra[3]! ri]
        let factorProof := if !la[4]!.hasLooseBVars && la[4]! == ra[4]! then
            mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.factor_ok_dite) (values.push la[4]!)
          else mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.factor_ok_states_dite)
            (values ++ #[.lam ln lt la[4]! li, .lam rn rt ra[4]! ri])
        pilotLogWrite "logs/driver-phase.txt" "split: factoring"
        -- Construct the known RHS without instantiating the factoring lemma's
        -- dependent type over both complete branch bodies.
        let value := mkAppN (mkConst ``dite [← getLevel la[2]!])
          #[la[2]!, p, args[2]!, values[5]!, values[6]!]
        let state ← if !la[4]!.hasLooseBVars && la[4]! == ra[4]! then pure la[4]! else
          pure (mkAppN (mkConst ``dite [← getLevel la[1]!])
            #[la[1]!, p, args[2]!, .lam ln lt la[4]! li, .lam rn rt ra[4]! ri])
        let factored := mkAppN left.getAppFn #[la[0]!, la[1]!, la[2]!, value, state]
        let resultTy := mkAppN (mkConst ``EStateM.Result left.getAppFn.constLevels!)
          #[la[0]!, la[1]!, la[2]!]
        let combined := mkAppN (mkConst ``Eq.trans [← getLevel resultTy])
          #[resultTy, e, out, factored, pf, factorProof]
        pilotLogWrite "logs/driver-phase.txt" "split: factored"
        return ← sharedCompose e factored combined
    return ← sharedCompose e out pf
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``Bool.casesOn then
    IsaWitness.Std.Kit.Pilot.Log.writeFile s!"logs/driver-conditional-{n}.txt"
      (← withOptions (fun o => o.setBool `pp.explicit true) <| pure (toString (← ppExpr e)))
    if args.size > 2 then
      let mut msg := ""
      for a in args.extract 0 (min 3 args.size) do
        msg := msg ++ s!"\nARG {← ppExpr a} FV={a.hasFVar} MV={a.hasMVar}"
      unless args[2]!.hasFVar || args[2]!.hasMVar do
        msg := msg ++ s!"\nWHNF {← ppExpr (← IsaWitness.Std.Kit.StepEval.closedWhnf args[2]!)}"
      IsaWitness.Std.Kit.Pilot.Log.append s!"logs/driver-conditional-{n}.txt"
          fun h => h.putStrLn msg
  if fn.isConstOf ``EStateM.Result.ok || fn.isConstOf ``EStateM.Result.error then
    let a := args[args.size - 2]!
    let s := args.back!
    let av ← normalizeValue a
    let sv ← normalizeState s
    let lemma := if fn.isConstOf ``EStateM.Result.ok
      then ``IsaWitness.Std.Kit.StepRuntime.ok_congr
      else ``IsaWitness.Std.Kit.StepRuntime.error_congr
    let pf := mkAppN (mkConst lemma)
      #[args[0]!, args[1]!, args[2]!, a, av.expr, s, sv.expr, av.proof, sv.proof]
    let (out, pf) ← align e pf
    return ← compose e out pf
  if fn.isConstOf ``ExceptT.bind && args.size == 8 then
    let resultType ← whnf (← inferType e)
    if resultType.isAppOfArity ``EStateM.Result 3 then
      let x := args[5]!
      let k := args[6]!
      let state := args[7]!
      let stateType ← inferType state
      let xr ← evaluate (mkApp x state)
      let symbolicLoop := !xr.expr.getAppFn.isConstOf ``EStateM.Result.ok &&
        !xr.expr.getAppFn.isConstOf ``EStateM.Result.error &&
        (xr.expr.getUsedConstants.contains ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop ||
          xr.expr.getUsedConstants.contains
              ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop ||
          containsCalleeNative xr.expr (← compositionalCalleesRef.get))
      if symbolicLoop then
        if let some (lens, frame) ← nativePreservedRegsLens? state xr.expr then
          let stats ← get
          let ((nativeK, continuationProof), stats') ← withLocalDeclD `exceptValue args[3]!
                                                         fun value =>
            withLocalDeclD `exceptState stateType fun current => do
              let restored ← reduceRestored (mkApp2 lens.restore (mkApp lens.project state) current)
              let (result, next) ← ((evaluate (mkApp2 k value restored)).run c).run stats
              let (valueExpr, proof) := ShareCommon.shareCommon (result.expr, result.proof)
              pure ((← mkLambdaFVars #[value,current] valueExpr,
                ← mkLambdaFVars #[value,current] proof), next)
          set stats'
          let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.exceptBind_native_frame
            #[lens.project, lens.restore, lens.selfProof, x, k, nativeK,
              state, xr.expr, xr.proof, frame, continuationProof]
          let (native, proof) ← align e proof
          return ← sharedCompose e native proof
        let stats ← get
        let ((nativeK, continuationProof), stats') ← withLocalDeclD `exceptValue args[3]!
                                                       fun value =>
          withLocalDeclD `exceptState stateType fun current => do
            let (result, next) ← ((evaluate (mkApp2 k value current)).run c).run stats
            let (valueExpr, proof) := ShareCommon.shareCommon (result.expr, result.proof)
            pure ((← mkLambdaFVars #[value,current] valueExpr,
              ← mkLambdaFVars #[value,current] proof), next)
        set stats'
        let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.exceptBind_native_cont
          #[x, k, nativeK, state, xr.expr, xr.proof, continuationProof]
        let (native, proof) ← align e proof
        return ← sharedCompose e native proof
  if fn.isConstOf ``EStateM.bind && args.size == 7 then
    let x := args[4]!
    let k := args[5]!
    let s := args[6]!
    let xr ← evaluate (mkApp x s)
    let xa := xr.expr.getAppArgs
    let xf := xr.expr.getAppFn
    if xf.isConstOf ``EStateM.Result.error then
      let pf := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.bind_error)
        (args.extract 0 4 ++ #[x,k,s,xa[xa.size-2]!,xa.back!,xr.proof])
      let (out, pf) ← align e pf
      return ← compose e out pf
    let nativeLoop := !xf.isConstOf ``EStateM.Result.ok &&
      (xr.expr.getUsedConstants.contains ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop ||
        xr.expr.getUsedConstants.contains ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop)
    let nativeComposed := !xf.isConstOf ``EStateM.Result.ok &&
      containsCalleeNative xr.expr (← compositionalCalleesRef.get)
    let frameableControl := !xf.isConstOf ``EStateM.Result.ok &&
      (nativeLoop || isNativeResultTree xr.expr || xf.isConstOf
          ``IsaWitness.Std.Kit.StepRuntime.resume)
    if nativeLoop || nativeComposed then
      if let some (lens, frame) ← nativePreservedRegsLens? s xr.expr then
        let stats ← get
        let ((nativeK, continuationProof), stats') ← withLocalDeclD `loopValue args[2]! fun a =>
          withLocalDeclD `loopState args[1]! fun current => do
            let restored ← reduceRestored (mkApp2 lens.restore (mkApp lens.project s) current)
            let (result, next) ← ((evaluate (mkApp2 k a restored)).run c).run stats
            let (value, proof) := ShareCommon.shareCommon (result.expr, result.proof)
            pure ((← mkLambdaFVars #[a,current] value,
              ← mkLambdaFVars #[a,current] proof), next)
        set stats'
        let native := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.resume)
          (args.extract 0 4 ++ #[nativeK, xr.expr])
        let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.bind_native_frame
          #[lens.project, lens.restore, lens.selfProof, x, k, nativeK,
            s, xr.expr, xr.proof, frame, continuationProof]
        pilotLogWrite "logs/driver-loop-frame.txt" "REGISTER_FRAME_PROVED\n"
        return ← sharedCompose e native proof
    if nativeLoop || nativeComposed || (!xf.isConstOf ``EStateM.Result.ok && !c.opaqueNames.isEmpty
        && containsOpaque xr.expr c.opaqueNames) then
      IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-frame-fallback.txt" fun out =>
        out.putStrLn s!"head={n} sourceAction={x.getAppFn.constName?} nativeHead={xf.constName?} \
            nativeArity={xa.size} continuationHead={k.getAppFn.constName?}"
      let stats ← get
      let ((nativeK, continuationProof), stats') ← withLocalDeclD `opaqueValue args[2]! fun a =>
        withLocalDeclD `opaqueState args[1]! fun t => do
          let (r, stats') ← ((evaluate (mkApp2 k a t)).run c).run stats
          let (value, proof) := ShareCommon.shareCommon (r.expr, r.proof)
          pure ((← mkLambdaFVars #[a,t] value, ← mkLambdaFVars #[a,t] proof), stats')
      set stats'
      let native := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.resume)
        (args.extract 0 4 ++ #[nativeK,xr.expr])
      let pf := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.bind_native_cont)
        (args.extract 0 4 ++ #[x,k,nativeK,s,xr.expr,xr.proof,continuationProof])
      return ← sharedCompose e native pf
    unless xf.isConstOf ``EStateM.Result.ok do
      let edge := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.bind_resume)
        (args.extract 0 4 ++ #[x,k,s,xr.expr,xr.proof])
      let (next, edge) ← align e edge
      let nr ← evaluate next
      return ← compose e nr.expr (← chain edge nr.proof)
    let originalState := xa.back!
    let stateHead := originalState.consumeMData.headBeta.getAppFn
    let stateResult ← if stateHead.isConstOf ``ite || stateHead.isConstOf ``dite then
      IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-state-projection.txt" fun h =>
        h.putStrLn s!"factored state projection head={n}"
      normalizeRegisters originalState
      else refl originalState
    let next := mkApp2 k xa[xa.size-2]! stateResult.expr
    let edge := mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.bind_ok)
      (args.extract 0 4 ++ #[x,k,s,xa[xa.size-2]!,originalState,xr.proof])
    let (_, edge) ← align e edge
    let stateEdge ← mkCongrArg (mkApp k xa[xa.size-2]!) stateResult.proof
    let nr ← evaluate next
    return ← compose e nr.expr (← chain edge (← chain stateEdge nr.proof))
  if fn.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resume && args.size == 6 then
    let k := args[4]!
    let r := args[5]!.consumeMData.headBeta
    let ra := r.getAppArgs
    let rf := r.getAppFn
    if rf.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resume && ra.size == 6 then
      let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resume_assoc #[k, ra[4]!, ra[5]!]
      let (next, proof) ← align e proof
      let result ← evaluate next
      return ← compose e result.expr (← chain proof result.proof)
    if rf.isConstOf ``ite || rf.isConstOf ``dite then
      let lemma := if rf.isConstOf ``dite then ``IsaWitness.Std.Kit.StepRuntime.resume_dite
                                                 else ``IsaWitness.Std.Kit.StepRuntime.resume_ite
      let pf := mkAppN (mkConst lemma)
        (args.extract 0 4 ++ #[k, ra[1]!, ra[2]!, ra[3]!, ra[4]!])
      let (next, pf) ← align e pf
      let nr ← evaluate next
      return ← compose e nr.expr (← chain pf nr.proof)
    if rf.isConstOf ``EStateM.Result.ok || rf.isConstOf ``EStateM.Result.error then
      let next := if rf.isConstOf ``EStateM.Result.ok then mkApp2 k ra[3]! ra[4]!
        else mkAppN (mkConst ``EStateM.Result.error rf.constLevels!)
               #[ra[0]!,ra[1]!,args[3]!,ra[3]!,ra[4]!]
      -- Instantiate a generic kernel-checked iota lemma, leaving the concrete
      -- continuation opaque instead of normalizing its entire body for rfl.
      let lemma := if rf.isConstOf ``EStateM.Result.ok then
        ``IsaWitness.Std.Kit.StepRuntime.resume_ok
            else ``IsaWitness.Std.Kit.StepRuntime.resume_error
      let edge ← mkAppM lemma #[k, ra[3]!, ra[4]!]
      let nr ← evaluate next
      return ← compose e nr.expr (← chain edge nr.proof)
    if containsCalleeNative r (← compositionalCalleesRef.get) ||
        r.getUsedConstants.contains ``IsaWitness.Std.Kit.StepRuntime.nativeIntRangeLoop ||
        r.getUsedConstants.contains ``IsaWitness.Std.Kit.StepRuntime.nativeExceptIntRangeLoop then
      if (← compositionalCalleesRef.get).contains rf.constName && !ra.isEmpty then
        let initial := ra.back!
        if ← isState (← inferType initial) then
          if let some (lens, frame) ← nativePreservedRegsLens? initial r then
            let stats ← get
            let ((nativeK, continuationProof), nextStats) ← withLocalDeclD `nativeValue args[2]!
                                                              fun value =>
              withLocalDeclD `nativeState args[1]! fun current => do
                let restored ← reduceRestored (mkApp2 lens.restore (mkApp lens.project initial)
                                 current)
                let (result, next) ← ((evaluate (mkApp2 k value restored)).run c).run stats
                let (valueExpr, proof) := ShareCommon.shareCommon (result.expr, result.proof)
                pure ((← mkLambdaFVars #[value,current] valueExpr,
                  ← mkLambdaFVars #[value,current] proof), next)
            set nextStats
            let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resume_native_frame
              #[lens.project, lens.restore, lens.selfProof, k, nativeK, initial, r, frame,
                  continuationProof]
            let (native, proof) ← align e proof
            return ← sharedCompose e native proof
      let stats ← get
      let ((nativeK, continuationProof), nextStats) ← withLocalDeclD `nativeValue args[2]!
                                                        fun value =>
        withLocalDeclD `nativeState args[1]! fun current => do
          let (result, next) ← ((evaluate (mkApp2 k value current)).run c).run stats
          let (valueExpr, proof) := ShareCommon.shareCommon (result.expr, result.proof)
          pure ((← mkLambdaFVars #[value,current] valueExpr,
            ← mkLambdaFVars #[value,current] proof), next)
      set nextStats
      let proof ← mkAppM ``IsaWitness.Std.Kit.StepRuntime.resume_native_cont
                    #[k, nativeK, r, continuationProof]
      let (native, proof) ← align e proof
      return ← sharedCompose e native proof
    if let .const rn _ := rf then
      if (← read).contractNames.contains rn then
        let rr ← evaluate r
        unless rr.expr == r do
          let pf ← mkCongrArg (mkAppN fn (args.extract 0 5)) rr.proof
          let next := mkApp (mkAppN fn (args.extract 0 5)) rr.expr
          let nr ← evaluate next
          return ← compose e nr.expr (← chain pf nr.proof)
    -- v15: constructor-case tree in resume position: push the continuation into every branch
    if let .const rn rlvls := rf then
      let isCases := rn.isStr && rn.getString! == "casesOn"
      let isRec := rn.isStr && rn.getString! == "rec"
      if isCases || isRec then
        if let .inductInfo ii ← getConstInfo rn.getPrefix then
          let nP := ii.numParams
          let nC := ii.ctors.length
          if ii.numIndices == 0 && (isCases || !ii.isRec) && ra.size ≥ nP + 2 + nC then
            let motive := ra[nP]!
            if motive.isLambda && !motive.bindingBody!.hasLooseBVars then
              let params := ra.extract 0 nP
              -- casesOn: params motive major minors extra;  rec: params motive minors major extra
              let major := if isCases then ra[nP + 1]! else ra[nP + 1 + nC]!
              let minors := if isCases then ra.extract (nP + 2) (nP + 2 + nC)
                                              else ra.extract (nP + 1) (nP + 1 + nC)
              let extra := ra.extract (nP + 2 + nC) ra.size
              let mkApp' (mot maj : Expr) (ms : Array Expr) : Array Expr :=
                if isCases then params ++ #[mot, maj] ++ ms else params ++ #[mot] ++ ms ++ #[maj]
              let pre := mkAppN fn (args.extract 0 5)
              let resTy ← inferType e
              let mut vals : Array Expr := #[]
              let mut prfs : Array Expr := #[]
              for i in [0:nC] do
                let nF := (← getConstInfoCtor ii.ctors[i]!).numFields
                let mi := minors[i]!
                let (v, pr) ← forallBoundedTelescope (← inferType mi) nF fun fs _ => do
                  let nr ← evaluate (mkApp pre (mkAppN (mkAppN mi fs) extra)).headBeta
                  return (← mkLambdaFVars fs nr.expr, ← mkLambdaFVars fs nr.proof)
                vals := vals.push v
                prfs := prfs.push pr
              let majTy ← inferType major
              let newMotive ← withLocalDeclD `caseValue majTy fun w => mkLambdaFVars #[w] resTy
              let native := mkAppN (mkConst rn rlvls) (mkApp' newMotive major vals)
              let proofMotive ← withLocalDeclD `caseValue majTy fun w => do
                let lhs := mkApp pre (mkAppN (mkConst rn rlvls) (mkApp' motive w minors ++ extra))
                let rhs := mkAppN (mkConst rn rlvls) (mkApp' newMotive w vals)
                mkLambdaFVars #[w] (← mkEq lhs rhs)
              let pf := mkAppN (mkConst rn (levelZero :: rlvls.tail))
                          (mkApp' proofMotive major prfs)
              pilotLogWrite "logs/driver-symbolic.txt" s!"RESUME-CASES {rn} ({nC} constructors)\n"
              return ← compose e native pf
    throwError "resume input is not a result or conditional: head={rf.constName?} arity={ra.size}"
  if let .const recName _ := fn then
    if let .recInfo info ← getConstInfo recName then
      let majorIdx := info.getMajorIdx
      if args.size > majorIdx then
        let originalMajor := args[majorIdx]!
        -- Nonrecursive structure eta exposes only demanded projections and is
        -- definitionally equal, including dependent structure field types.
        let major := (← constructorEta? originalMajor).getD originalMajor
        -- Constructor iota does not demand field normalization. In particular,
        -- rewriting a dependent major's fields first changes its codomain.
        let constructorHead ← match major.consumeMData.headBeta.getAppFn with
          | .const name _ => do
            match ← getConstInfo name with
            | .ctorInfo _ => pure true
            | _ => pure false
          | _ => pure false
        let mr ← if constructorHead then refl major else normalizeValue major
        if !constructorHead && mr.expr.hasFVar then
          if let some result ← finiteRecursorControl e mr.expr then return result
        unless ← isDefEq major mr.expr do
          let majorFn := mkAppN fn (args.extract 0 majorIdx)
          let .forallE _ _ resultType _ ← whnf (← inferType majorFn)
            | throwError "recursor major function is not a function"
          if resultType.hasLooseBVar 0 then
            let edge ← rewriteDependentMajor e majorIdx mr
            let result ← evaluate edge.expr
            return ← compose e result.expr (← chain edge.proof result.proof)
        let prefixArgs := (args.extract 0 (majorIdx + 1)).set! majorIdx mr.expr
        let firstMinor := info.getFirstMinorIdx
        let rec abstractMinors (i : Nat) (as' xs vs : Array Expr) : MetaM (Expr × Expr) := do
          if i < firstMinor + info.numMinors then
            let a := as'[i]!
            withLocalDeclD `minor (← inferType a) fun v =>
              abstractMinors (i + 1) (as'.set! i v) (xs.push v) (vs.push a)
          else
            let generic := mkAppN fn as'
            let some out ← reduceRecMatcher? generic | do
              let msg ← withOptions (fun o => o.set `pp.maxSteps (2000 : Nat)) do
                pure s!"recursor={recName} \
                    major={← ppExpr major}\nnormalized={← ppExpr mr.expr}\n\
                    fvars={mr.expr.hasFVar}\n"
              pilotLogWrite "logs/driver-recursor.txt" msg
              throwError "recursor major remains symbolic; diagnostic logs/driver-recursor.txt"
            let r ← IsaWitness.Std.Kit.StepEval.certify generic {expr := out}
            let some pf := r.proof? | throwError "recursor unchanged"
            return (out.replaceFVars xs vs, pf.replaceFVars xs vs)
        let (out, pf) ← abstractMinors firstMinor prefixArgs #[] #[]
        let originalPrefix := mkAppN fn (args.extract 0 (majorIdx + 1))
        let newPrefix := mkAppN fn prefixArgs
        -- Normalizing the major premise can use local equations, so its
        -- certificate must be lifted through the recursor instead of replaced
        -- by reflexivity (which is valid only for definitional reduction).
        let edge ← if ← isDefEq major mr.expr then
          -- Retain definitional reduction for dependent recursor motives.
          IsaWitness.Std.Kit.StepEval.certify originalPrefix {expr := newPrefix}
        else do
          let majorFn := mkAppN fn (args.extract 0 majorIdx)
          let majorProof ← mkCongrArg majorFn mr.proof
          IsaWitness.Std.Kit.StepEval.certify originalPrefix
              {expr := newPrefix, proof? := some majorProof}
        let mut pf ← match edge.proof? with | some ep => chain ep pf | none => pure pf
        let mut out := out
        for a in args.extract (majorIdx + 1) args.size do
          pf ← mkCongrFun pf a
          out := mkApp out a
        let nr ← evaluate out
        return ← compose e nr.expr (← chain pf nr.proof)
  -- Reduce an entire closed conditional before it is applied to a state.
  if let some r ← IsaWitness.Std.Kit.StepEval.closedIte e then
    let some pf := r.proof? | throwError "conditional missing proof"
    let nr ← evaluate r.expr
    return ← compose e nr.expr (← chain pf nr.proof)
  if let some r ← dependentConditional e then
    let nr ← evaluate r.expr
    return ← compose e nr.expr (← chain r.proof nr.proof)
  if let .const c _ := fn then
    if let some info ← getMatcherInfo? c then
      if info.numDiscrs == 1 then
        let di := info.numParams + 1
        let arity := di + 1 + info.numAlts
        if args.size >= arity then
          let d := args[di]!
          let dt ← whnf (← inferType d)
          let dr ← if dt.isAppOf ``EStateM.Result then evaluate d else normalizeValue d
          let matcher := mkAppN fn ((args.extract 0 arity).set! di dr.expr)
          let rf := dr.expr.getAppFn
          let ra := dr.expr.getAppArgs
          -- fam-heapv2 v17c: discriminant = X.rec / X.casesOn (non-recursive, index-free,
          -- non-dependent motive) -> push the matcher into every constructor branch; proof = the
          -- same recursor over the branch proofs
          if let .const rn rlvls := rf then
            let isCases := rn.isStr && rn.getString! == "casesOn"
            let isRec := rn.isStr && rn.getString! == "rec"
            if isCases || isRec then
              if let .inductInfo ii ← getConstInfo rn.getPrefix then
                let nP := ii.numParams
                let nC := ii.ctors.length
                if ii.numIndices == 0 && !ii.isRec && ra.size == nP + 2 + nC then
                  let motive := ra[nP]!
                  if motive.isLambda && !motive.bindingBody!.hasLooseBVars then
                    let params := ra.extract 0 nP
                    let major := if isCases then ra[nP + 1]! else ra[nP + 1 + nC]!
                    let minors := if isCases then ra.extract (nP + 2) (nP + 2 + nC)
                                                    else ra.extract (nP + 1) (nP + 1 + nC)
                    let mkApp' (mot maj : Expr) (ms : Array Expr) : Array Expr :=
                      if isCases then params ++ #[mot, maj] ++ ms
                                        else params ++ #[mot] ++ ms ++ #[maj]
                    let extraM := args.extract arity args.size
                    let pfxM := args.extract 0 arity
                    let F ← withLocalDeclD `m dt fun m => do mkLambdaFVars #[m] (mkAppN
                                                               (mkAppN fn (pfxM.set! di m)) extraM)
                    let resTy ← inferType e
                    let mut vals : Array Expr := #[]
                    let mut prfs : Array Expr := #[]
                    for i in [0:nC] do
                      let nF := (← getConstInfoCtor ii.ctors[i]!).numFields
                      let mi := minors[i]!
                      let (v, pr) ← forallBoundedTelescope (← inferType mi) nF fun fs _ => do
                        let nr ← evaluate (mkApp F (mkAppN mi fs).headBeta).headBeta
                        return (← mkLambdaFVars fs nr.expr, ← mkLambdaFVars fs nr.proof)
                      vals := vals.push v
                      prfs := prfs.push pr
                    let majTy ← inferType major
                    let newMotive ← withLocalDeclD `caseValue majTy
                                      fun w => mkLambdaFVars #[w] resTy
                    let native := mkAppN (mkConst rn rlvls) (mkApp' newMotive major vals)
                    let lvlRes ← getLevel resTy
                    let proofMotive ← withLocalDeclD `caseValue majTy fun w => do
                      let lhs := mkApp F (mkAppN (mkConst rn rlvls) (mkApp' motive w minors))
                      let rhs := mkAppN (mkConst rn (lvlRes :: rlvls.tail))
                                   (mkApp' newMotive w vals)
                      mkLambdaFVars #[w] (← mkEq lhs rhs)
                    let native := mkAppN (mkConst rn (lvlRes :: rlvls.tail))
                                    (mkApp' newMotive major vals)
                    let pf := mkAppN (mkConst rn (levelZero :: rlvls.tail))
                                (mkApp' proofMotive major prfs)
                    let pd ← if ← isDefEq d dr.expr then mkEqRefl e else mkCongrArg F dr.proof
                    pilotLogWrite "logs/driver-symbolic.txt"
                        s!"MATCH-INTO-CASES matcher={c} over {rn} ({nC})\n"
                    return ← compose e native (← mkEqTrans pd pf)
          -- fam-heapv2 v17e: stuck EStateM.Result discriminant (opaque callee result) -> split on
          -- it directly (ok / error kept)
          if dt.isAppOfArity ``EStateM.Result 3 then
            let rfName := rf.constName?
            let isCtorR := rf.isConstOf ``EStateM.Result.ok || rf.isConstOf ``EStateM.Result.error
            let isCondR := rf.isConstOf ``ite || rf.isConstOf ``dite
            let isResume := rf.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resume
            let isRecR := match rfName with | some n => n.isStr && (n.getString! == "rec" ||
                                                          n.getString! == "casesOn") | none => false
            if !isCtorR && !isCondR && !isResume && !isRecR && !(← isConstructorApp dr.expr) then
              let tArgs := dt.getAppArgs
              let (eps, sig, alp) := (tArgs[0]!, tArgs[1]!, tArgs[2]!)
              let extraE := args.extract arity args.size
              let pfxE := args.extract 0 arity
              let F ← withLocalDeclD `m dt fun m => do mkLambdaFVars #[m] (mkAppN
                                                         (mkAppN fn (pfxE.set! di m)) extraE)
              let resultTy ← inferType e
              let (vOk, pOk) ← withLocalDeclD `a alp fun a => withLocalDeclD `st sig fun st => do
                let nr ← evaluate (mkApp F (← mkAppOptM ``EStateM.Result.ok #[some eps, some sig,
                                                some alp, some a, some st])).headBeta
                return (← mkLambdaFVars #[a, st] nr.expr, ← mkLambdaFVars #[a, st] nr.proof)
              let (vErr, pErr) ← withLocalDeclD `err eps
                                   fun er => withLocalDeclD `st sig fun st => do
                let nr ← evaluate (mkApp F (← mkAppOptM ``EStateM.Result.error #[some eps, some sig,
                                                some alp, some er, some st])).headBeta
                return (← mkLambdaFVars #[er, st] nr.expr, ← mkLambdaFVars #[er, st] nr.proof)
              let nativeMotive ← withLocalDeclD `w dt fun w => mkLambdaFVars #[w] resultTy
              let r := dr.expr
              let native ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                             nativeMotive, some r, some vOk, some vErr]
              let proofMotive ← withLocalDeclD `w dt fun w => do
                let rhs ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                            nativeMotive, some w, some vOk, some vErr]
                mkLambdaFVars #[w] (← mkEq (mkApp F w) rhs)
              let pf ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                         proofMotive, some r, some pOk, some pErr]
              let pd ← if ← isDefEq d dr.expr then mkEqRefl e else mkCongrArg F dr.proof
              pilotLogWrite "logs/driver-symbolic.txt"
                  s!"RESULT-SPLIT matcher={c} on opaque {rfName} (ok / error kept)\n"
              return ← compose e native (← mkEqTrans pd pf)
          -- fam-heapv2 v17b: discriminant = IsaWitness.Std.Kit.StepRuntime.resume k r with r stuck
          -- -> split on r (ok / error), error case kept
          if rf.isConstOf ``IsaWitness.Std.Kit.StepRuntime.resume && ra.size == 6 then
            let k := ra[4]!
            let r := ra[5]!
            let rHead := r.consumeMData.headBeta.getAppFn
            let rIsCtor := rHead.isConstOf ``EStateM.Result.ok || rHead.isConstOf
                             ``EStateM.Result.error
            let rIsCond := rHead.isConstOf ``ite || rHead.isConstOf ``dite
            if !rIsCtor && !rIsCond then
              let rTy ← whnf (← inferType r)
              if rTy.isAppOfArity ``EStateM.Result 3 then
                let rArgs := rTy.getAppArgs
                let (eps, sig, alp) := (rArgs[0]!, rArgs[1]!, rArgs[2]!)
                let extra := args.extract arity args.size
                let pfx := args.extract 0 arity
                let F ← withLocalDeclD `m dt fun m => do mkLambdaFVars #[m] (mkAppN
                                                           (mkAppN fn (pfx.set! di m)) extra)
                let resultTy ← inferType e
                -- ok branch
                let (vOk, pOk) ← withLocalDeclD `a alp fun a => withLocalDeclD `st sig fun st => do
                  let nr ← evaluate (mkApp F (mkApp2 k a st)).headBeta
                  return (← mkLambdaFVars #[a, st] nr.expr, ← mkLambdaFVars #[a, st] nr.proof)
                -- error branch
                let (vErr, pErr) ← withLocalDeclD `err eps
                                     fun er => withLocalDeclD `st sig fun st => do
                  let errRes ← mkAppOptM ``EStateM.Result.error #[some eps, some sig, some
                                 (← inferType (mkApp2 k (← mkFreshExprMVar alp) st) >>= fun t => do
                      let t ← whnf t; pure t.getAppArgs[2]!), some er, some st]
                  let nr ← evaluate (mkApp F errRes).headBeta
                  return (← mkLambdaFVars #[er, st] nr.expr, ← mkLambdaFVars #[er, st] nr.proof)
                let nativeMotive ← withLocalDeclD `w rTy fun w => mkLambdaFVars #[w] resultTy
                let native ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                               nativeMotive, some r, some vOk, some vErr]
                let proofMotive ← withLocalDeclD `w rTy fun w => do
                  let lhs := mkApp F (mkAppN (mkConst ``IsaWitness.Std.Kit.StepRuntime.resume
                               rf.constLevels!) (ra.set! 5 w))
                  let rhs ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                              nativeMotive, some w, some vOk, some vErr]
                  mkLambdaFVars #[w] (← mkEq lhs rhs)
                let pf ← mkAppOptM ``EStateM.Result.casesOn #[some eps, some sig, some alp, some
                           proofMotive, some r, some pOk, some pErr]
                let pd ← if ← isDefEq d dr.expr then mkEqRefl e else mkCongrArg F dr.proof
                pilotLogWrite "logs/driver-symbolic.txt"
                    s!"RESUME-SPLIT matcher={c} on opaque result (ok / error kept)\n"
                return ← compose e native (← mkEqTrans pd pf)
          let conditionalDiscriminant := (rf.isConstOf ``ite || rf.isConstOf ``dite) && ra.size == 5
          let reducible ← if conditionalDiscriminant then pure false else
            pure (match ← reduceMatcher? matcher with | .reduced _ => true | _ => false)
          if !reducible && !conditionalDiscriminant then
            if let some result ← finiteMatcherControl e dr.expr then return result
          if !reducible &&
              !dr.expr.getAppFn.isConstOf ``ite && !dr.expr.getAppFn.isConstOf ``dite then
            if let .const enumName _ := dt then
              if let .inductInfo enumInfo ← getConstInfo enumName then
                let flat ← enumInfo.ctors.allM
                             fun ctor => return (← getConstInfoCtor ctor).numFields == 0
                if enumInfo.numParams == 0 && flat then
                  let ef ← withLocalDeclD `enumValue dt fun v =>
                    mkLambdaFVars #[v] (e.replace fun t => if t == d then some v else none)
                  let mut values := #[]
                  let mut proofs := #[]
                  for ctor in enumInfo.ctors do
                    let r ← evaluate (mkApp ef (mkConst ctor)).headBeta
                    values := values.push r.expr
                    proofs := proofs.push r.proof
                  let same := values.all (· == values[0]!)
                  let resultTy ← inferType e
                  let nativeMotive ← withLocalDeclD `enumValue dt
                                       fun v => mkLambdaFVars #[v] resultTy
                  let casesName := enumName ++ `casesOn
                  let native ← if same then pure values[0]! else
                    mkAppOptM casesName (#[some nativeMotive, some d] ++ values.map some)
                  let proofMotive ← withLocalDeclD `enumValue dt fun v => do
                    let nv ← if same then pure native else
                      mkAppOptM casesName (#[some nativeMotive, some v] ++ values.map some)
                    mkLambdaFVars #[v] (← mkEq (mkApp ef v) nv)
                  let pf ← mkAppOptM casesName (#[some proofMotive, some d] ++ proofs.map some)
                  return ← compose e native pf
          -- v4: a matcher stuck on a symbolic value (e.g. the opaqueValue of a native
          -- continuation, PreSailME.run's early-exit match) is lowered by casesOn over
          -- that free variable: each constructor branch is evaluated under its fields,
          -- and the proof is the same casesOn over the branch proofs (iota-defeq).
          -- Only non-recursive, non-indexed, non-Prop inductives with <= 8 constructors.
          if !reducible && !conditionalDiscriminant &&
              (← do let w ← whnf dt; pure (w.isConstOf ``Nat || w.isConstOf ``Int || w.isAppOfArity
                              ``BitVec 1)) then
            let eqns? ← try some <$> Lean.Meta.Match.getEquationsFor c catch _ => pure none
            if let some eqns := eqns? then
              let mut lits : Array Expr := #[]
              let mut dflt? : Option Name := none
              let mut ok := true
              for eqn in eqns.eqnNames do
                let k? ← forallTelescopeReducing
                           (← inferType (← mkConstWithFreshMVarLevels eqn)) fun _ b => do
                  let some (_, l, _) := b.eq? | return (none : Option (Option Expr))
                  let la := l.getAppArgs
                  if la.size ≤ di then return none
                  let k ← instantiateMVars la[di]!
                  if k.isFVar then return some none
                  if k.hasFVar || k.hasExprMVar then return none
                  return some (some k)
                match k? with
                | some (some k) => lits := lits.push k
                | some none => if dflt?.isNone then dflt? := some eqn else ok := false
                | none => ok := false
              if let some dflt := dflt? then
                if ok && !lits.isEmpty && lits.size ≤ 64 then
                  pilotLogWrite "logs/driver-symbolic.txt"
                      s!"LOWERED matcher={c} by literal split ({lits.size} literals + default)\n"
                  let extra := args.extract arity args.size
                  let pfx := args.extract 0 arity
                  let P ← withLocalDeclD `m dt fun m => do mkLambdaFVars #[m] (mkAppN
                                                             (mkAppN fn (pfx.set! di m)) extra)
                  let (native, pf) ← literalSplitGo P dr.expr lits dflt 0 #[]
                  let pd ← if ← isDefEq d dr.expr then mkEqRefl e else mkCongrArg P dr.proof
                  return ← compose e native (← mkEqTrans pd pf)
          if !reducible && !conditionalDiscriminant then
            let resultTy ← inferType e
            let mut split? : Option (Expr × InductiveVal × List Level × Array Expr) := none
            -- only the early-exit shape: the discriminant IS the free variable, or a
            -- constructor application with it as a direct argument
            let dHead := dr.expr.getAppFn
            let isCtor ← isConstructorApp dr.expr
            let direct : Array FVarId :=
              if dr.expr.isFVar then #[dr.expr.fvarId!]
              else if dHead.isConst && isCtor then
                (dr.expr.getAppArgs.filter (·.isFVar)).map (·.fvarId!)
              else #[]
            for fv in direct do
              if split?.isNone then
                let v := mkFVar fv
                let vt ← whnf (← inferType v)
                if let .const indName lvls := vt.getAppFn then
                  if let .inductInfo ii ← getConstInfo indName then
                    if ii.numIndices == 0 && !ii.isRec && ii.ctors.length ≤ 8 &&
                        !(← isProp vt) && !resultTy.containsFVar fv then
                      split? := some (v, ii, lvls, vt.getAppArgs.extract 0 ii.numParams)
            if let some (v, ii, lvls, params) := split? then
              pilotLogWrite "logs/driver-symbolic.txt"
                  s!"LOWERED matcher={c} by casesOn {ii.name}\n"
              let ef ← mkLambdaFVars #[v] e
              let mut values := #[]
              let mut proofs := #[]
              for ctor in ii.ctors do
                let ctorApp := mkAppN (mkConst ctor lvls) params
                let (val, prf) ← forallTelescope (← inferType ctorApp) fun fs _ => do
                  let r ← evaluate (mkApp ef (mkAppN ctorApp fs)).headBeta
                  return (← mkLambdaFVars fs r.expr, ← mkLambdaFVars fs r.proof)
                values := values.push val
                proofs := proofs.push prf
              let vt ← inferType v
              let casesName := ii.name ++ `casesOn
              let nativeMotive ← withLocalDeclD `caseValue vt fun w => mkLambdaFVars #[w] resultTy
              let native ← mkAppOptM casesName (params.map some ++ #[some nativeMotive, some v] ++
                             values.map some)
              let proofMotive ← withLocalDeclD `caseValue vt fun w => do
                let nw ← mkAppOptM casesName (params.map some ++ #[some nativeMotive, some w] ++
                           values.map some)
                mkLambdaFVars #[w] (← mkEq (mkApp ef w).headBeta nw)
              let pf ← mkAppOptM casesName (params.map some ++ #[some proofMotive, some v] ++
                         proofs.map some)
              return ← compose e native pf
          let f ← withLocalDeclD `discriminant (← inferType d) fun v =>
            mkLambdaFVars #[v] (mkAppN fn ((args.extract 0 arity).set! di v))
          let (out, ipf) ← do
            if conditionalDiscriminant then
              let lemma := if rf.isConstOf ``dite
                then ``IsaWitness.Std.Kit.StepRuntime.apply_dite
                else ``IsaWitness.Std.Kit.StepRuntime.apply_ite
              let pf ← mkAppOptM lemma #[none, none, some f, some ra[1]!, some ra[2]!, some ra[3]!,
                                   some ra[4]!]
              align matcher pf
            else
              match ← reduceMatcher? matcher with
              | .reduced _ => IsaWitness.Std.Kit.StepEval.iotaCertificate matcher
              | _ => do
                pilotLogWrite "logs/driver-symbolic.txt"
                  s!"matcher={c} discrIndex={di} arity={arity}\ndiscrHead={d.getAppFn.constName?} \
                      discrArgs={d.getAppNumArgs}\ndiscrType={← ppExpr dt}\n\
                      normalizedHead={dr.expr.getAppFn.constName?}\n\
                      normalized={(← withOptions
                        (fun o => (o.set `pp.proofs false).set `pp.maxSteps (20000 : Nat))
                        (ppExpr dr.expr))}\n"
                throwError "symbolic matcher remains in {c}; diagnostic logs/driver-symbolic.txt"
          let originalPrefix := mkAppN fn (args.extract 0 arity)
          let cp ← if ← isDefEq d dr.expr then
              mkExpectedTypeHint (← mkEqRefl originalPrefix) (← mkEq originalPrefix matcher)
            else mkCongrArg f dr.proof
          let mut pf ← chain cp ipf
          let mut out := out
          for a in args.extract arity args.size do
            pf ← mkCongrFun pf a
            out := mkApp out a
          let nr ← evaluate out
          return ← compose e nr.expr (← chain pf nr.proof)
  -- Class projections select a monad operation; only the function head is reduced.
  if let .proj .. := fn then
    if let some f ← withTransparency .all <| reduceProj? fn then
      let fp ← IsaWitness.Std.Kit.StepEval.certify fn { expr := f }
      let mut pf := fp.proof?.getD (← mkEqRefl fn)
      for a in args do pf ← mkCongrFun pf a
      let next := mkAppN f args
      let nr ← evaluate next
      return ← compose e nr.expr (← chain pf nr.proof)
  if fn.isLet then
    let .letE _ _ v b _ := fn | unreachable!
    let out := b.instantiate1 v
    let fp ← IsaWitness.Std.Kit.StepEval.certify fn { expr := out }
    let mut pf := fp.proof?.getD (← mkEqRefl fn)
    for a in args do pf ← mkCongrFun pf a
    let next := mkAppN out args
    let nr ← evaluate next
    return ← compose e nr.expr (← chain pf nr.proof)
  if fn.isLambda || e.isLet then
    let next := match e with
      | .letE _ _ v b _ => b.instantiate1 v
      | _ => e.headBeta
    if next == e then throwError "head beta made no progress"
    let pf ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e next)
    let edge ← certified e next pf
    let nr ← evaluate next
    return ← compose e nr.expr (← chain edge.proof nr.proof)
  let edge ← delta e
  if edge.expr == e then throwError "delta made no progress: {fn}"
  let nr ← evaluate edge.expr
  return ← compose e nr.expr (← chain edge.proof nr.proof)

/-- Exhaustively lift small finite controls from a symbolic recursion measure.
The bound is a search budget, never an instruction-domain restriction. Every
value is covered by a kernel-reduced closed finite enumeration certificate. -/
partial def finiteRecursorControl (e major : Expr) : EvalM (Option EvalResult) := do
  let rec select : Nat → Array Expr → EvalM (Option (Expr × Nat))
    | 0, _ => pure none
    | fuel+1, excluded => do
      let some (control,width) ← FiniteControl.choose major 3 excluded | return none
      let normalized ← normalizeValue control
      if normalized.expr != control then select fuel (excluded.push control)
      else pure (some (control,width))
  let some (control,width) ← select 256 #[] | return none
  let (values,_,coverProof) ← FiniteControl.cover width
  let c ← read
  let initial ← get
  let callback := fun (term : Expr) (facts : Array Expr) (state : Stats) => do
    let mut thms := c.simp.simpTheorems[0]!
    for fact in facts do
      thms ← thms.add (.other (← mkFreshUserName `recursorFiniteLocal)) #[] fact
    let simp := c.simp.setSimpTheorems #[thms]
    let (result,nextState) ← ((evaluate term).run {c with simp}).run state
    pure (FiniteControl.Result.mk result.expr result.proof nextState)
  pilotLogWrite "logs/driver-finite-control.txt"
    s!"width={width} alternatives={values.size} shared derived/FV control"
  let result ← FiniteControl.branches callback e control values 0
    (mkApp coverProof control) #[] initial
  set result.state
  return some ⟨result.expr,result.proof⟩

end
@[command_elab driveCmd] def elabDrive : CommandElab := fun stx => do
  let `(drive_spec $ni:ident, $ti:ident : $t:term) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  -- `_root_.A.B` names are taken as given (private natives / eqs outside the public namespace)
  let qualify (id : Name) : Name := if id.getRoot == `_root_
                                      then id.replacePrefix `_root_ .anonymous else ns ++ id
  let nn := qualify ni.getId
  let tn := qualify ti.getId
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    lambdaTelescope e fun xs body => do
      IsaWitness.Std.Kit.StepEval.resetLookupFactCaches
      let mut thms ← getSimpTheorems
      thms ← thms.addDeclToUnfold ``Sail.BitVec.length
      thms ← thms.addDeclToUnfold ``Sail.Vector.length
      let mut data := #[]
      let mut hyps := #[]
      for x in xs do
        if ← isProp (← inferType x) then
          thms ← thms.add (.fvar x.fvarId!) #[] x
          let normalized ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact x
          if normalized != x then
            thms ← thms.add (.other (← mkFreshUserName `lookupFact)) #[] normalized
          for proj in ← IsaWitness.Std.Kit.StepEval.propFieldProjections x do
            thms ← thms.add (.other (← mkFreshUserName `ctxField)) #[] proj
            let pn ← IsaWitness.Std.Kit.StepEval.normalizeLookupFact proj
            if pn != proj then thms ← thms.add (.other (← mkFreshUserName `ctxFieldLookup)) #[] pn
          hyps := hyps.push x
        else data := data.push x
      let ctx ← Simp.mkContext { maxSteps := 20000, dsimp := true, decide := false }
        #[thms] (← getSimpCongrTheorems)
      let procs := #[← Simp.getSimprocs]
      pilotLogWrite "logs/driver.trace.txt" ""
      let start ← IO.monoMsNow
      let summaries ← summaryExt.getTheorems
      let envNames := (← IO.getEnv "EVAL_OPAQUE_CALLEES").getD ""
      let optNames := pilot.evalOpaqueCallees.get (← getOptions)
      let names := (if optNames != "" then optNames else envNames).splitOn ","
      let opaqueNames := (names.filter (· != "")).toArray.map fun s =>
        (s.splitOn ".").foldl Name.str Name.anonymous
      let mut summaries := summaries
      let mut opaqueNames := opaqueNames
      let mut contractNames : Array Name := #[]
      let mut contractThms : Array Name := #[]
      let mut contractArgs : Array (Name × Array (Name × String)) := #[]
      for entry in ((pilot.contractArgs.get (← getOptions)).splitOn ";").filter
                                                 (·.any (· != ' ')) do
        let parts := entry.splitOn ":="
        if parts.length < 2 then throwError "pilot.contractArgs: malformed entry {entry}"
        let cname := (((parts.head!).replace " " "").splitOn ".").foldl Name.str Name.anonymous
        let rest := ":=".intercalate parts.tail!
        -- (b := term) groups, balanced parentheses
        let mut binds : Array (Name × String) := #[]
        let mut depth := 0
        let mut cur := ""
        for ch in rest.toList do
          if ch == '(' then
            if depth > 0 then cur := cur.push ch
            depth := depth + 1
          else if ch == ')' then
            depth := depth - 1
            if depth > 0 then cur := cur.push ch
            else
              let kv := cur.splitOn ":="
              if kv.length < 2
                  then throwError "pilot.contractArgs: binder group without := in {entry}"
              binds := binds.push (Name.mkSimple ((kv.head!).replace " " ""), ":=".intercalate
                         kv.tail!)
              cur := ""
          else if depth > 0 then cur := cur.push ch
        contractArgs := contractArgs.push (cname, binds)
        IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-contracts.txt"
            fun out => out.putStrLn s!"contractArgs {cname}: {binds.map (·.1)}"
      for cs in ((pilot.contracts.get (← getOptions)).splitOn ",").filter (· != "") do
        let cn := (cs.splitOn ".").foldl Name.str Name.anonymous
        let (contractProof, contractType) ← resolveContract cn
        let (lhsHead, rhsHead, isFrame) ← forallTelescopeReducing contractType fun _ cbody => do
          let (l, fr) ← match ← contractLhs? cbody with
            | some x => pure x
            | none => match ← contractLhsGeneral? cbody with
              | some l => pure (l, 3)
              | none => throwError "pilot.contracts: {cn} is neither `call = rhs` nor `∃ xs, ... ∧ \
                  call = .ok V t ∧ ...`"
          let rv := match cbody.eq? with
            | some (_, _, r) => if r.isAppOfArity ``EStateM.Result.ok 5
                                  then r.getAppArgs[3]!.getAppFn.constName? else none
            | none => none
          pure (l.getAppFn.constName?, rv, fr != 0)
        let some h := lhsHead | throwError "pilot.contracts: {cn} has no constant head"
        unless contractNames.contains h do contractNames := contractNames.push h
        unless opaqueNames.contains h do opaqueNames := opaqueNames.push h
        if let some rv := rhsHead then
          if (← getConstInfo rv).isDefinition && rv.toString.endsWith "_spec_val" then
            unless opaqueNames.contains rv do opaqueNames := opaqueNames.push rv
        contractThms := contractThms.push cn
        unless isFrame do
          summaries ← if contractProof.isFVar then
            summaries.add (.fvar contractProof.fvarId!) #[] contractProof
          else summaries.addConst cn
        IsaWitness.Std.Kit.Pilot.Log.append "logs/driver-contracts.txt"
            fun out => out.putStrLn s!"contract {cn} head={h} value={rhsHead}"
      compositionalCalleesRef.set #[]
      contractFactsRef.set #[]
      let envCompositional := ((← IO.getEnv "EVAL_COMPOSITIONAL_NATIVE").getD "0") == "1"
      let compositionalNative := pilot.evalCompositionalNative.get
                                   (← getOptions) || envCompositional
      let (r, stats) ← ((evaluate body).run { simp := ctx, procs, summaries, opaqueNames,
                                                        contractNames, contractThms, contractArgs,
                                                            compositionalNative }).run {}
      let specialized ← rewriteNativeProfile r.expr
      let specializedProof ← chain r.proof (specialized.proof?.getD (← mkEqRefl r.expr))
      let r : EvalResult := ⟨specialized.expr, specializedProof⟩
      -- Reuse checked RHS lemmas after matcher reduction as well: reducing a model
      -- matcher can expose fresh helper calls after the first normalization pass.
      let rhsNames := ((pilot.rhsLemmas.get (← getOptions)).splitOn ",").filter (· != "")
      let normalizeRhs (r : EvalResult) : MetaM EvalResult := do
        if rhsNames.isEmpty then return r
        let mut rthms : SimpTheorems := {}
        for nm in rhsNames do
          let n := (nm.splitOn ".").foldl Name.str Name.anonymous
          let ci ← getConstInfo n
          -- Public module imports hide theorem bodies behind proposition signatures.
          -- Classify rewrite facts by their checked type, not that header's body kind.
          -- This does not grant origin/axiom admission; compiled closure gates remain separate.
          rthms ← if ← isProp ci.type then rthms.addConst n else rthms.addDeclToUnfold n
        let rctx ← Simp.mkContext
                     { maxSteps := 200000, beta := true, zeta := true, decide := false }
          #[rthms] (← getSimpCongrTheorems)
        let (res, _) ← Lean.Meta.simp r.expr rctx (simprocs := #[← Simp.getSimprocs])
        pilotLogWrite "logs/driver-rhs.txt" s!"rhsLemmas {rhsNames}: changed={res.expr != r.expr}"
        pure ⟨res.expr, ← chain r.proof (res.proof?.getD (← mkEqRefl r.expr))⟩
      let r ← normalizeRhs r
      -- env-provider-v5: scrub premise-carrying PROOF subterms (proof irrelevance) before the leak
      -- check.
      let hypIds := hyps.map (·.fvarId!)
      let mentions (x : Expr) : Bool := hypIds.any x.containsFVar
      let rootFVars := (collectFVars {} r.expr).fvarSet
      -- native-1 (FullTranslate payload, hunk 8): stage-3 interface natives abstract over their
      -- proved premises; keep their private Classical.choose witness terms intact (the public
      -- _witness still re-abstracts choices).
      let protectChoices := (← interfaceNameRef.get).isSome
      let witnessInterface := protectChoices && r.expr.getUsedConstants.contains ``Classical.choose
      let (scrubbed, changed) ← if witnessInterface || !hypIds.any rootFVars.contains
                                  then pure (r.expr, false) else do
        let e ← Meta.transform r.expr (pre := fun x => do
          if protectChoices && x.getAppFn.isConstOf ``Classical.choose then return .done x
          if !mentions x then return .done x
          let ty ← try inferType x catch _ => return .continue
          unless ← isProp ty do return .continue
          let ty := (← instantiateMVars ty).headBeta
          if mentions ty then return .continue
          -- dfc1 d34c: only when decide actually evaluates to true (else the proof would fail only
          -- at the kernel)
          try
            let d ← mkDecide ty
            let dv ← withTransparency .all (whnf d)
            unless dv.isConstOf ``Bool.true do return .continue
            let pf ← mkDecideProof ty
            return .done pf
          catch _ => return .continue)
        pure (e, true)
      -- no structural (==) comparison: the native is a heavily shared DAG
      let r : EvalResult ← if !changed then pure r else do
        pilotLogWrite "logs/driver-scrub.txt" "scrubbed premise-carrying proof subterms in native"
        pure ⟨scrubbed, ← mkExpectedTypeHint r.proof (← mkEq body scrubbed)⟩
      -- env-provider-v7 (dfc1 c584): model matchers left in the native are reduced when possible;
      -- the rest is flagged.
      pilotLogWrite "logs/driver-postphase.txt"
          s!"scrub returned; matcher entering {← IO.monoMsNow}"
      let reduced ← Lean.Meta.transform r.expr (post := fun x => do
        let .const fn _ := x.getAppFn | return TransformStep.continue
        unless ← Lean.Meta.isMatcher fn do return TransformStep.continue
        match ← Lean.Meta.reduceMatcher? x with
        | .reduced y => return TransformStep.visit y
        | _ => return TransformStep.continue)
      let r : EvalResult ← if reduced == r.expr then pure r else do
        pilotLogWrite "logs/driver-sealed.txt" "reduced model matcher applications in native"
        pure ⟨reduced, ← mkExpectedTypeHint r.proof (← mkEq body reduced)⟩
      let r ← normalizeRhs r
      let opaqueSet : Std.HashSet Name := opaqueNames.foldl (fun acc n => acc.insert n) {}
      let mut left : Array Name := #[]
      for c in r.expr.getUsedConstants do
        if ← Lean.Meta.isMatcher c then
          if (`ArmFull).isPrefixOf c then left := left.push c
        else if (`ArmFull.Functions).isPrefixOf c && !opaqueSet.contains c then
          if let some (.defnInfo _) := (← getEnv).find? c then left := left.push c
      unless left.isEmpty do
        IsaWitness.Std.Kit.Pilot.Log.writeFile s!"logs/{nn}.driver-sealed.txt" (toString left)
        if pilot.refuseSealed.get (← getOptions) then
          throwError "sealed model constants left in native {nn}: {left}"
        else logWarning m!"sealed model constants left in native {nn} (flagged, consumers of this \
            spec need an interface lemma): {left}"
      pilotLogWrite "logs/driver-postphase.txt"
          s!"matcher returned; capture entering {← IO.monoMsNow}"
      if pilot.refusePanic.get (← getOptions) then
        checkNativePanicPaths r.expr
      let nativeFVars := (collectFVars {} r.expr).fvarSet
      let proofIndexed := hyps.any (fun h => nativeFVars.contains h.fvarId!)
      if proofIndexed then
        unless r.expr.getUsedConstants.contains ``Classical.choose &&
            (← interfaceNameRef.get).isSome do
          throwError "premise leaked into native"
      -- (native-1) stage-3 witnesses depend on their proved contract premises: the native abstracts
      -- over the premises too in that case only; the public statement is the _witness
      -- re-abstraction
      if proofIndexed then data := xs
      let val := ShareCommon.shareCommon (← mkLambdaFVars data r.expr)
      pilotLogWrite "logs/driver-postphase.txt" s!"value type entering {← IO.monoMsNow}"
      let valTy ← inferType val
      pilotLogWrite "logs/driver-phase.txt" "native declaration: kernel enter"
      addDecl (.defnDecl {
        name := nn
        levelParams := []
        type := valTy
        value := val
        hints := .abbrev
        safety := .safe })
      enableRealizationsForConst nn
      let ty ← mkForallFVars xs (← mkEq body (mkAppN (mkConst nn) data))
      let pf := ShareCommon.shareCommon (← mkLambdaFVars xs r.proof)
      pilotLogWrite "logs/driver-phase.txt" "final equation: kernel enter"
      withOptions (fun o => o.setBool `Elab.async false) <|
        addDecl (.thmDecl { name := tn, levelParams := [], type := ty, value := pf })
      pilotLogWrite "logs/driver-phase.txt" "final equation: kernel returned"
      if pilot.emitCaseEqualities.get (← getOptions) then
        let counter ← IO.mkRef 0
        emitNativeCaseEqualities tn body r.expr r.proof xs counter
        logInfo m!"{tn}: emitted {← counter.get} exact conditional-path case equalities"

      -- lever 1: emit the behaviour-level interface lemma (value + frame) from the evaluated
      -- native.
      if let some si ← interfaceNameRef.get then
        let native := r.expr
        let some st ← data.findM? (fun x => do
            let ty ← whnfR (← inferType x); pure (ty.isAppOf
                                ``Sail.ConcurrencyInterfaceV1.SequentialState))
          | throwError "drive_interface {si}: no state binder"
        let stTy ← inferType st
        -- tail-call form: the native is K t0 for a constant continuation K (an opaque callee such
        -- as nativeAtCounter)
        let contK : Option Expr ← do
          if native.isApp && native.appFn!.isConst then
            if ← isDefEq (← inferType native.appArg!) stTy
                              then pure (some native.appFn!) else pure none
          else pure none
        let closed := native.isAppOfArity ``EStateM.Result.ok 5 || contK.isSome
        let leafState := if contK.isSome then native.appArg! else native.getArg! 4
        let bodyTy ← inferType body
        let field (f : Name) (x : Expr) : MetaM Expr := mkAppM f #[x]
        let frameOf (tv : Expr) : MetaM Expr := do
          mkAppM ``And #[← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs tv)
                                     (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs
                                          st),
            ← mkAppM ``And #[← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem tv)
                                         (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem
                                              st),
              ← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events tv)
                          (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events st)]]
        -- EStateM.Result ε σ α : read ε σ α from the body's type
        let resTy ← whnfR bodyTy
        unless resTy.isAppOfArity ``EStateM.Result 3
            do throwError "drive_interface {si}: body is not an EStateM.Result"
        let εT := resTy.getArg! 0; let σT := resTy.getArg! 1; let αT := resTy.getArg! 2
        let mkOk (v tv : Expr) : MetaM Expr := mkAppOptM ``EStateM.Result.ok #[εT, σT, αT, v, tv]
        -- Exit-B (dfc1 ea69 b): canonical proof subterms in the stated value (driver certificate
        -- constants such as _evalStep_N are numbered by evaluation order); closed decidable proofs
        -- become the canonical decide proof.
        let canonE (e : Expr) : MetaM Expr :=
          Lean.Meta.transform e (pre := fun x => do
            if x.isSort || x.isForall then return TransformStep.continue
            let ty ← try inferType x catch _ => return TransformStep.continue
            unless ← isProp ty do return TransformStep.continue
            if x.hasFVar || ty.hasFVar then return TransformStep.continue
            try
              let ty := (← instantiateMVars ty).headBeta
              let dv ← withTransparency .all (whnf (← mkDecide ty))
              unless dv.isConstOf ``Bool.true do return TransformStep.continue
              return TransformStep.done (← mkDecideProof ty)
            catch _ => return TransformStep.continue)
        let canonV ← if !closed || contK.isSome then pure (Lean.mkConst `True)
                                                       else canonE (native.getArg! 3)
        -- write-set form : in the closed case each frame target is the evaluated component,
        -- canonicalized, or the input component when definitionally equal (pure frame).
        let tgt (f : Name) : MetaM Expr := do
          let si ← field f st
          if !closed then return si
          let ti ← field f leafState
          if ← isDefEq ti si then return si
          canonE (← whnfR ti)
        let regsT ← tgt ``Sail.ConcurrencyInterfaceV1.SequentialState.regs
        let memT ← tgt ``Sail.ConcurrencyInterfaceV1.SequentialState.mem
        let evT ← tgt ``Sail.ConcurrencyInterfaceV1.SequentialState.events
        let frameOf (tv : Expr) : MetaM Expr := do
          mkAppM ``And #[← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs tv)
                                     regsT,
            ← mkAppM ``And #[← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem tv)
                                         memT,
              ← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events tv) evT]]
        -- dfc1 6a91 / Xlate 3d2a: FULL-state frame. Closed: call = .ok v T (or K T) with T = s when
        -- definitional, else the exact evaluated state; exists-value: ∃ v, call = .ok v s (every
        -- leaf must preserve the state).
        let stateT ← if closed then
            (do
              if ← isDefEq leafState st then pure st else
              -- projection normalization: (StructCtor ... f_i ...).field_i ~> f_i, so the stated
              -- state is readable
              let pn ← Lean.Meta.transform (← instantiateMVars leafState) (post := fun x => do
                let .const fn _ := x.getAppFn | return TransformStep.continue
                let some info ← getProjectionFnInfo? fn | return TransformStep.continue
                if x.getAppNumArgs != info.numParams + 1 then return TransformStep.continue
                let sx := x.appArg!
                let .const cn _ := sx.getAppFn | return TransformStep.continue
                unless cn == info.ctorName do return TransformStep.continue
                let args := sx.getAppArgs
                if args.size != info.numParams + (← getConstInfoCtor cn).numFields
                                                      then return TransformStep.continue
                return TransformStep.visit args[info.numParams + info.i]!)
              canonE pn)
          else pure st
        let stmtOf (b : Expr) : MetaM Expr := do
          if closed then
            let rhs ← match contK with
              | some k => pure (mkApp k stateT)
              | none => mkOk canonV stateT
            mkEq b rhs
          else
            withLocalDeclD `v αT fun vv => do
              mkAppM ``Exists #[← mkLambdaFVars #[vv] (← mkEq b (← mkOk vv st))]
        let stmt ← stmtOf body
        let nativeApp := mkAppN (mkConst nn) data
        let mv2 ← mkFreshExprSyntheticOpaqueMVar (← stmtOf nativeApp)
        let nId := mkIdent nn
        let tac ← if closed then
            `(tactic| (unfold $nId:ident; (repeat' split)
                                             <;> first | rfl | (exfalso; simp_all; done)))
          else
            `(tactic| (unfold $nId:ident; (repeat' split)
                                             <;> first | exact ⟨_, rfl⟩
                                                           | (exfalso; simp_all; done)))
        let savedT ← Lean.Elab.Term.saveState
        let savedTMsgs := (← getThe Core.State).messages
        let errsBefore := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                               |>.length
        let leaves := nativeLeafCount (← instantiateMVars native)
        let splitMax := pilot.emitSplitMax.get (← getOptions)
        let t0 ← IO.monoMsNow
        let mainRan ← if leaves > splitMax then
            pilotLogWrite "logs/driver-emit.txt"
                s!"main emit tactic SKIPPED: {leaves} leaves > emitSplitMax {splitMax}"
            pure false
          else
            -- v22: main tactic unbudgeted again (regression iface-hostel0 needs > 4M heartbeats; it
            -- is leaf-gated by v18)
            try Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.runTactic mv2.mvarId! tac .term);
                pure true
            catch _ => pure false
        pilotLogWrite "logs/driver-emit.txt"
            s!"main emit tactic: leaves={leaves} ran={mainRan} ms={(← IO.monoMsNow) - t0}"
        let errsAfter := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                              |>.length
        let p2try ← instantiateMVars mv2
        -- runTactic may LOG unsolved goals instead of throwing: count new errors / sorry / mvars as
        -- failure
        let mainOk := mainRan && errsAfter == errsBefore && !p2try.hasSorry && !p2try.hasMVar
        unless mainOk do
          savedT.restore
          modifyThe Core.State fun st => { st with messages := savedTMsgs }
          -- decision-tree fallback (lean-runtime 8e2a): state the call as its canonicalized native
          -- decision tree (path conditions + opaque tail calls), proved by the evaluation equation
          -- (definitional unfolding).
          let rawTree := leaves > splitMax
          let tree0 ← if rawTree then instantiateMVars native
                                        else canonE (← instantiateMVars native)
          -- Exit-B canonical orientation (dfc1 8c34): dite with unused h -> ite; (b = false) -> ¬(b
          -- = true); ite_not swaps
          let nthms ← (({} : SimpTheorems).addConst ``dite_eq_ite)
          let nthms ← nthms.addConst ``Bool.not_eq_true (inv := true)
          let nthms ← nthms.addConst ``ite_not
          let nctx ← Simp.mkContext { maxSteps := 100000 } #[nthms] (← getSimpCongrTheorems)
          let tS ← IO.monoMsNow
          let (nres, _) ← if rawTree
            then pure (({ expr := tree0 } : Simp.Result), ({} : Simp.Stats))
            else Lean.Meta.simp tree0 nctx
          if rawTree then pilotLogWrite "logs/driver-emit.txt"
                            s!"raw tree statement: {leaves} leaves > emitSplitMax {splitMax}"
          pilotLogWrite "logs/driver-emit.txt" s!"tree simp ms={(← IO.monoMsNow) - tS}"
          let tpf0 ← mkExpectedTypeHint (mkAppN (mkConst tn) xs) (← mkEq body tree0)
          let tpf ← match nres.proof? with
            | some np => mkEqTrans tpf0 np
            | none => pure tpf0
          -- Canonical statement construction may expose more reducible helpers.
          -- Normalize the actual public RHS, retaining its checked equality proof.
          let finalTree ← normalizeRhs ⟨nres.expr, tpf⟩
          let tree := finalTree.expr
          let tpf := finalTree.proof
          let tstmt ← mkEq body tree
          let tused := (collectFVars (collectFVars {} (← instantiateMVars r.proof)) tree).fvarSet
          let mut tunused := #[]
          for h in hyps do
            unless tused.contains h.fvarId!
                do tunused := tunused.push (← h.fvarId!.getDecl).userName
          unless tunused.isEmpty do
            if pilot.keepEvalFacts.get (← getOptions) then
              logInfo m!"drive_interface {si}: keeping evaluation-guidance facts unused by the \
                  proof term: {tunused}"
            else
              throwError "drive_interface {si}: listed facts not used by the proof (premise_min): \
                  {tunused}; remove them from the spec"
          let tty ← mkForallFVars xs tstmt
          let tval ← mkLambdaFVars xs tpf
          let tA ← IO.monoMsNow
          withOptions (fun o => o.setBool `Elab.async false) <|
            addDecl (.thmDecl
                { name := si, levelParams := [], type := tty,
                  value := ShareCommon.shareCommon tval })
          pilotLogWrite "logs/driver-emit.txt" s!"tree addDecl ms={(← IO.monoMsNow) - tA}"
          logInfo m!"interface {si}: form=decision-tree facts={hyps.size} (all used)"
          if rawTree then
            logInfo m!"interface {si}: _frame / _ok corollaries skipped ({leaves} leaves > \
                emitSplitMax {splitMax})"
          for (suffix, withFrame) in (if rawTree then [] else [("_frame", true), ("_ok", false)]) do
            let cname := si.appendAfter suffix
            let stTy ← inferType st
            let stmtFor (b : Expr) : MetaM Expr := withLocalDeclD `v αT
                                                     fun vv => withLocalDeclD `t stTy fun tt => do
              let eqc ← mkEq b (← mkOk vv tt)
              let core ← if withFrame then do
                  let fr ← mkAppM ``And #[← mkEq
                        (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs tt)
                      (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs st),
                    ← mkAppM ``And #[← mkEq
                          (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem tt)
                        (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem st),
                      ← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events tt)
                                  (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events
                                       st)]]
                  mkAppM ``And #[eqc, fr]
                else pure eqc
              mkAppM ``Exists #[← mkLambdaFVars #[vv]
                                    (← mkAppM ``Exists #[← mkLambdaFVars #[tt] core])]
            let cstmt ← stmtFor body
            let cmv ← mkFreshExprSyntheticOpaqueMVar (← stmtFor tree)
            let ctac ← if withFrame then
                `(tactic| (show IsaWitness.Std.Kit.Pilot.Contract.FrameOK _ _; repeat'
                    (first
                      | (apply IsaWitness.Std.Kit.Pilot.Contract.FrameOK.ite <;> intro)
                      | (apply IsaWitness.Std.Kit.Pilot.Contract.FrameOK.dite <;> intro)
                      | exact ⟨_, _, rfl, rfl, rfl, rfl⟩
                      | (exfalso; simp_all; done))))
              else `(tactic| (show IsaWitness.Std.Kit.Pilot.Contract.ResultOK _; repeat'
                  (first
                    | (apply IsaWitness.Std.Kit.Pilot.Contract.ResultOK.ite <;> intro)
                    | (apply IsaWitness.Std.Kit.Pilot.Contract.ResultOK.dite <;> intro)
                    | exact ⟨_, _, rfl⟩
                    | (exfalso; simp_all; done))))
            let cSaved ← Lean.Elab.Term.saveState
            let cMsgs := (← getThe Core.State).messages
            let cBefore := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                                |>.length
            let tC ← IO.monoMsNow
            let cran ← pilotBudgeted (Lean.Elab.Term.withoutErrToSorry
                         (Lean.Elab.Term.runTactic cmv.mvarId! ctac .term))
            pilotLogWrite "logs/driver-emit.txt"
                s!"corollary {suffix} tactic ran={cran} ms={(← IO.monoMsNow) - tC}"
            let cAfter := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                               |>.length
            let cpTree ← instantiateMVars cmv
            let cmotive ← withLocalDeclD `b bodyTy fun b => do mkLambdaFVars #[b] (← stmtFor b)
            let cp ← if cpTree.hasSorry || cpTree.hasMVar
                       then pure cpTree else mkAppM ``Eq.mpr #[← mkCongrArg cmotive tpf, cpTree]
            if cran && cAfter == cBefore && !cp.hasSorry && !cp.hasMVar then
              let cty ← mkForallFVars xs cstmt
              let cval ← mkLambdaFVars xs cp
              let tD ← IO.monoMsNow
              withOptions (fun o => o.setBool `Elab.async false) <|
                addDecl (.thmDecl
                    { name := cname, levelParams := [], type := cty,
                      value := ShareCommon.shareCommon cval })
              pilotLogWrite "logs/driver-emit.txt"
                  s!"corollary {suffix} addDecl ms={(← IO.monoMsNow) - tD}"
              logInfo m!"interface {cname}: decision-tree {if withFrame then "3-field
                  frame" else "ok"} corollary"
            else
              cSaved.restore
              modifyThe Core.State fun st => { st with messages := cMsgs }
              logInfo m!"interface {si}: no decision-tree {suffix} corollary (a leaf writes \
                  regs/mem/events or an error leaf is not refutable)"
          -- fam-crypto (Driver v12-val): <si>_val, emitted when every ok leaf of the tree returns
          -- the same value V (syntactically, after instantiation; V may not mention dite-bound
          -- hypotheses). Optional: no trace on failure. env v21: the _val corollary is tree-wide
          -- too; skipped above emitSplitMax like _frame / _ok (v20)
          let valsO ← if rawTree then pure none else (try pilotTreeOkVals tree catch _ => pure none)
          match valsO with
          | some vals =>
            if h0 : vals.size > 0 then
              let V ← instantiateMVars vals[0]
              let same ← vals.allM fun v => do return (← instantiateMVars v) == V
              if same then
                let cname := si.appendAfter "_val"
                let stTy ← inferType st
                let stmtV (b : Expr) : MetaM Expr := withLocalDeclD `t stTy fun tt => do
                  let eqc ← mkEq b (← mkOk V tt)
                  let fr ← mkAppM ``And #[← mkEq
                        (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs tt)
                      (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs st),
                    ← mkAppM ``And #[← mkEq
                          (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem tt)
                        (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem st),
                      ← mkEq (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events tt)
                                  (← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events
                                       st)]]
                  mkAppM ``Exists #[← mkLambdaFVars #[tt] (← mkAppM ``And #[eqc, fr])]
                let cstmt ← stmtV body
                let cmv ← mkFreshExprSyntheticOpaqueMVar (← stmtV tree)
                let ctac ← `(tactic| (show IsaWitness.Std.Kit.Pilot.Contract.ValueOK _ _ _; repeat'
                    (first
                      | (apply IsaWitness.Std.Kit.Pilot.Contract.ValueOK.ite <;> intro)
                      | (apply IsaWitness.Std.Kit.Pilot.Contract.ValueOK.dite <;> intro)
                      | exact ⟨_, rfl, rfl, rfl, rfl⟩
                      | (exfalso; simp_all; done))))
                let cSaved ← Lean.Elab.Term.saveState
                let cMsgs := (← getThe Core.State).messages
                let cBefore := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                                    |>.length
                let cran ← try Lean.Elab.Term.withoutErrToSorry
                                 (Lean.Elab.Term.runTactic cmv.mvarId! ctac .term); pure true
                  catch _ => pure false
                let cAfter := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                                   |>.length
                let cpTree ← instantiateMVars cmv
                let cmotive ← withLocalDeclD `b bodyTy fun b => do mkLambdaFVars #[b] (← stmtV b)
                let cp ← if cpTree.hasSorry || cpTree.hasMVar
                           then pure cpTree else mkAppM ``Eq.mpr #[← mkCongrArg cmotive tpf, cpTree]
                if cran && cAfter == cBefore && !cp.hasSorry && !cp.hasMVar then
                  let cty ← mkForallFVars xs cstmt
                  let cval ← mkLambdaFVars xs cp
                  withOptions (fun o => o.setBool `Elab.async false) <|
                    addDecl (.thmDecl
                        { name := cname, levelParams := [], type := cty,
                          value := ShareCommon.shareCommon cval })
                  logInfo m!"interface {cname}: decision-tree common-value corollary"
                else
                  cSaved.restore
                  modifyThe Core.State fun st => { st with messages := cMsgs }
                  logInfo m!"interface {si}: no decision-tree _val corollary (proof of the \
                      common-value tree failed)"
              else logInfo m!"interface {si}: no decision-tree _val corollary (ok leaves return \
                  different values)"
            else logInfo m!"interface {si}: no decision-tree _val corollary (no ok leaf)"
          | none => logInfo m!"interface {si}: no decision-tree _val corollary (a leaf is neither \
              ok nor error, or a value depends on a branch hypothesis)"
          return
        let rest : List Nat := []
        let p2 ← instantiateMVars mv2
        -- premise_min (dfc1 a91a/07e0): every listed fact must be used by the evaluation proof or
        -- the leaf proofs.
        let used := (collectFVars (collectFVars {} (← instantiateMVars r.proof)) p2).fvarSet
        let mut unused := #[]
        for h in hyps do
          unless used.contains h.fvarId! do unused := unused.push (← h.fvarId!.getDecl).userName
        unless unused.isEmpty do
          if pilot.keepEvalFacts.get (← getOptions) then
            logInfo m!"drive_interface {si}: keeping evaluation-guidance facts unused by the proof \
                term: {unused}"
          else
            throwError "drive_interface {si}: listed facts not used by the proof (premise_min): \
                {unused}; remove them from the spec"
        let motive ← withLocalDeclD `b bodyTy fun b => do mkLambdaFVars #[b] (← stmtOf b)
        let eqPf := mkAppN (mkConst tn) xs
        let pf ← mkAppM ``Eq.mpr #[← mkCongrArg motive eqPf, p2]
        -- Closed interfaces also canonicalize values/state after evaluation.
        -- Apply RHS lemmas to that final equality without rewriting its source call.
        let (stmt, pf) ← match stmt.eq? with
          | some (_, lhs, rhs) => do
            let finalResult ← normalizeRhs ⟨rhs, pf⟩
            pure (← mkEq lhs finalResult.expr, finalResult.proof)
          | none => pure (stmt, pf)
        let ity ← mkForallFVars xs stmt
        let mv ← mkFreshExprMVar ity
        mv.mvarId!.assign (← mkLambdaFVars xs pf)
        let ipf ← instantiateMVars mv
        if ipf.hasMVar then throwError "drive_interface {si}: proof incomplete"
        if ipf.hasSorry
            then throwError "drive_interface {si}: generated proof contains sorry (a leaf did not \
                close); not emitted"
        withOptions (fun o => o.setBool `Elab.async false) <|
          addDecl (.thmDecl
              { name := si, levelParams := [], type := ity, value := ShareCommon.shareCommon ipf })
        pilotLogWrite "logs/driver-interface.txt" s!"emitted {si} closed={closed} {rest.length}"
        -- Preserve the actual proved call and all in-scope past-call facts for
        -- a canonical semantic corollary; no witness substitution occurs here.
        do
          let xsSet := xs.foldl (fun acc x => acc.insert x.fvarId!) ({} : Std.HashSet FVarId)
          let inScope (e : Expr) := (collectFVars {} e).fvarIds.all xsSet.contains
          let facts := (← contractFactsRef.get).filter fun (t, pr) => inScope t && inScope pr
          let mut statement := stmt
          let mut proof := mkAppN (mkConst si) xs
          for (t, pr) in facts.toList.reverse do
            statement ← mkAppM ``And #[t, statement]
            proof ← mkAppM ``And.intro #[pr, proof]
          let ty ← mkForallFVars xs statement
          let value ← mkLambdaFVars xs proof
          let (ty, value) := ShareCommon.shareCommon (ty, value)
          withOptions (fun o => o.setBool `Elab.async false) <|
            addDecl (.thmDecl {name := si.appendAfter "_payload",
                                         levelParams := [], type := ty, value := value})
          logInfo m!"interface {si}: payload emitted, {facts.size} proved past-call facts"
        -- stage 3b: re-abstract Classical.choose witnesses of stage-3 contracts as ∃ binders +
        -- their hypotheses
        if pilot.emitWitness.get (← getOptions) then do
          let isChoose (x : Expr) : Bool := x.isAppOfArity ``Classical.choose 3 || x.isAppOfArity
                                              ``Classical.choose_spec 3
          -- collect choose subterms of the statement (outermost occurrences)
          let coll (x : Expr) (acc : Array Expr) : Array Expr :=
            let rec visit (x : Expr) (acc : Array Expr)
                (seen : Std.HashSet Expr) : Array Expr × Std.HashSet Expr :=
              if seen.contains x then (acc, seen) else
              let seen := seen.insert x
              if isChoose x then (if acc.contains x then acc else acc.push x, seen) else
              match x with
              | .app f a =>
                let (acc, seen) := visit f acc seen
                visit a acc seen
              | .lam _ d b _ | .forallE _ d b _ =>
                let (acc, seen) := visit d acc seen
                visit b acc seen
              | .letE _ ty v b _ =>
                let (acc, seen) := visit ty acc seen
                let (acc, seen) := visit v acc seen
                visit b acc seen
              | .mdata _ e | .proj _ _ e => visit e acc seen
              | _ => (acc, seen)
            (visit x acc {}).1
          let xsSet := xs.foldl (fun s x => s.insert x.fvarId!) ({} : Std.HashSet FVarId)
          let inScope (e : Expr) : Bool := (collectFVars {} e).fvarIds.all xsSet.contains
          let ws0 := coll stmt #[]
          unless ws0.isEmpty do
            let allFacts := (← contractFactsRef.get).filter fun (c, pr) => inScope c && inScope pr
            let mut ws := ws0
            -- facts mentioning a witness (and their own witnesses)
            let mut facts : Array (Expr × Expr) := #[]
            -- (v11, dfc1 2597 (3)) fixpoint: a fact that adds witnesses can make earlier-skipped
            -- facts relevant
            let mut taken : Array Bool := allFacts.map fun _ => false
            let mut changed := true
            let mut rounds := 0
            while changed do
             changed := false
             rounds := rounds + 1
             for i in [0:allFacts.size] do
              pilotLogWrite "logs/driver-witness-stage.txt"
                  s!"facts round={rounds} i={i} witnesses={ws.size}"
              if taken[i]! then continue
              let (c, pr) := allFacts[i]!
              let cw := coll c #[]
              -- canonicalize the fact's witness terms to the statement's (defeq by proof
              -- irrelevance)
              let mut c' := c
              let mut hits := false
              let mut fresh : Array Expr := #[]
              for w in cw do
                let mut found := false
                for w' in ws do
                  if !found then
                    let same := w == w'
                    let sameData := w.isAppOfArity ``Classical.choose 3 && w'.isAppOfArity
                                      ``Classical.choose 3
                    if same || (sameData && (← isDefEq w w')) then
                      c' ← Lean.Meta.transform c' (pre := fun x => do
                        unless isChoose x do return .continue
                        return .done (if x == w then w' else x))
                      found := true
                if found then hits := true else fresh := fresh.push w
              if hits then
                facts := facts.push (c', pr)
                taken := taken.set! i true
                changed := true
                for w in fresh do unless ws.contains w do ws := ws.push w
            -- Include proof witnesses too: replacing data inside choose_spec alone can
            -- invalidate its dependent predicate. Close the atom set under types.
            let mut cursor := 0
            while cursor < ws.size do
              pilotLogWrite "logs/driver-witness-stage.txt"
                  s!"types cursor={cursor} witnesses={ws.size}"
              for dependency in coll (← inferType ws[cursor]!) #[] do
                unless ws.contains dependency do ws := ws.push dependency
              cursor := cursor + 1
              if ws.size > 512
                  then throwError "stage-3 witness dependency closure exceeds 512 atoms"
            let mut ordered : Array Expr := #[]
            let mut pending := ws
            while !pending.isEmpty do
              let mut next : Array Expr := #[]
              let mut progress := false
              for atom in pending do
                let dependencies := coll (← inferType atom) #[]
                if dependencies.all (fun d => ordered.contains d) then
                  ordered := ordered.push atom
                  progress := true
                else next := next.push atom
              unless progress do throwError "stage-3 cyclic witness-type dependency"
              pending := next
            ws := ordered
            pilotLogWrite "logs/driver-witness-stage.txt" s!"ordered witnesses={ws.size}"
            let factProps := facts.map (·.1)
            let body0 ← if factProps.isEmpty then pure stmt else do
              let last := factProps.back!
              let rest ← (factProps.pop).foldrM (fun c acc => mkAppM ``And #[c, acc]) last
              mkAppM ``And #[stmt, rest]
            let replace (expression : Expr) (fvs : Array Expr) : MetaM Expr :=
              Lean.Meta.transform expression (pre := fun x => do
                unless isChoose x do return .continue
                for i in [:fvs.size] do
                  if x == ws[i]! then return .done fvs[i]!
                for i in [:fvs.size] do
                  if x.isAppOfArity ``Classical.choose 3 && ws[i]!.isAppOfArity ``Classical.choose 3
                      then
                    if ← isDefEq x ws[i]! then return .done fvs[i]!
                return .done x)
            let rec abstractDependent (indices : List Nat) (fvs : Array Expr) : MetaM Expr := do
              match indices with
              | [] => replace body0 fvs
              | i :: remaining =>
                let domain ← replace (← inferType ws[i]!) fvs
                withLocalDeclD (Name.mkSimple s!"w{i}") domain fun witnessVar => do
                  let rest ← abstractDependent remaining (fvs.push witnessVar)
                  mkAppM ``Exists #[← mkLambdaFVars #[witnessVar] rest]
            pilotLogWrite "logs/driver-witness-stage.txt" "abstracting dependent type"
            let wty ← abstractDependent (List.range ws.size) #[]
            -- proof: Exists.intro chain, then And.intro chain
            let mut tys : Array Expr := #[wty]
            let mut cur := wty
            for i in [0:ws.size] do
              cur := (mkApp cur.appArg! ws[i]!).headBeta
              tys := tys.push cur
            let factPfs ← facts.mapM fun (c, pr) => mkExpectedTypeHint pr c
            let mut inner := mkAppN (mkConst si) xs
            if !factPfs.isEmpty then
              let rest ← (factPfs.pop).foldrM (fun pr acc => mkAppM ``And.intro #[pr, acc])
                                                               factPfs.back!
              inner ← mkAppM ``And.intro #[inner, rest]
            inner ← mkExpectedTypeHint inner tys.back!
            for i in (List.range ws.size).reverse do
              let ex := tys[i]!
              inner ← mkAppOptM ``Exists.intro #[none, some ex.appArg!, some ws[i]!, some inner]
            pilotLogWrite "logs/driver-witness-stage.txt" "witness proof constructed"
            let wName := si.appendAfter "_witness"
            let wT ← instantiateMVars (← mkForallFVars xs wty)
            if (wT.find? (·.isConstOf ``Classical.choose)).isSome then
              pilotLogWrite "logs/driver-interface.txt"
                  s!"REFUSED {wName}: witness type still contains Classical.choose"
              throwError "drive_interface {wName}: witness type still contains Classical.choose \
                  (re-abstraction incomplete); not emitted"
            let wV ← mkLambdaFVars xs inner
            let (wT, wV) := ShareCommon.shareCommon (wT, wV)
            pilotLogWrite "logs/driver-witness-stage.txt" "kernel entering shared witness theorem"
            withOptions (fun o => o.setBool `Elab.async false) <|
              addDecl (.thmDecl { name := wName, levelParams := [], type := wT, value := wV })
            pilotLogWrite "logs/driver-witness-stage.txt" "kernel accepted witness theorem"
            logInfo m!"interface {wName}: {ws.size} stage-3 witnesses re-abstracted with \
                {facts.size} hypotheses ({rounds} fixpoint rounds)"
        -- stage-1 contracts: an exists-value interface also yields a full-state contract usable by
        -- pilot.contracts
        unless closed do
          let inh? ← try some <$> synthInstance (← mkAppM ``Inhabited #[αT]) catch _ => pure none
          if inh?.isSome then
            let valName := si.appendAfter "_val"
            let conName := si.appendAfter "_contract"
            let vval ← mkLambdaFVars data (← mkAppM ``IsaWitness.Std.Kit.Pilot.Contract.resultValue
                                               #[body])
            let vty ← inferType vval
            withOptions (fun o => o.setBool `Elab.async false) <|
              addDecl (.defnDecl
                  { name := valName, levelParams := [], type := vty, value := vval,
                    hints := .opaque, safety := .safe })
            let cstmt ← mkEq body (← mkOk (mkAppN (mkConst valName) data) st)
            let cpf ← mkExpectedTypeHint (← mkAppM ``IsaWitness.Std.Kit.Pilot.Contract.of_exists
                                              #[mkAppN (mkConst si) xs]) cstmt
            let cty ← mkForallFVars xs cstmt
            let cval ← mkLambdaFVars xs cpf
            withOptions (fun o => o.setBool `Elab.async false) <|
              addDecl (.thmDecl { name := conName, levelParams := [], type := cty, value := cval })
            logInfo m!"interface {conName}: full-state contract, value {valName}"
        -- corollary S_frame (dfc1 6a91 / Xlate 3d2a): the 3-field observable frame, proved on the
        -- native by leaf splits
        let frameName := si.appendAfter "_frame"
        let fieldEq (f : Name) (tv : Expr) : MetaM Expr := do mkEq (← field f tv) (← field f st)
        let frame3 (tv : Expr) : MetaM Expr := do
          mkAppM ``And #[← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.regs tv,
            ← mkAppM ``And #[← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.mem tv,
              ← fieldEq ``Sail.ConcurrencyInterfaceV1.SequentialState.events tv]]
        let fstmtOf (b : Expr) : MetaM Expr := do
          let rhsOf (vv tv : Expr) : MetaM Expr := match contK with
            | some k => pure (mkApp k tv)
            | none => mkOk vv tv
          if closed then
            withLocalDeclD `t stTy fun tv => do
              mkAppM ``Exists #[← mkLambdaFVars #[tv]
                                    (← mkAppM ``And #[← mkEq b (← rhsOf canonV tv), ← frame3 tv])]
          else
            withLocalDeclD `v αT fun vv => withLocalDeclD `t stTy fun tv => do
              let inner ← mkAppM ``Exists #[← mkLambdaFVars #[tv]
                (← mkAppM ``And #[← mkEq b (← rhsOf vv tv), ← frame3 tv])]
              mkAppM ``Exists #[← mkLambdaFVars #[vv] inner]
        let fmv ← mkFreshExprSyntheticOpaqueMVar (← fstmtOf nativeApp)
        let ftac ← if closed then
            `(tactic| (unfold $nId:ident; (repeat' split)
                                             <;> first | exact ⟨_, rfl, rfl, rfl, rfl⟩
                                                           | (exfalso; simp_all; done)))
          else
            `(tactic| (unfold $nId:ident; (repeat' split)
                                             <;> first | exact ⟨_, _, rfl, rfl, rfl, rfl⟩
                                                           | (exfalso; simp_all; done)))
        -- skip the corollary when the stated state visibly writes regs/mem/events (it would be
        -- false anyway)
        let visiblyWrites : Bool ← do
          if !closed || stateT == st then pure false else
          if stateT.isAppOf ``Sail.ConcurrencyInterfaceV1.SequentialState.mk then
            let args := stateT.getAppArgs
            -- params: Regs, c, inst; fields: regs, choiceState, choiceOcc, mem, tags, cycleCount,
            -- sailOutput, events
            let rS ← field ``Sail.ConcurrencyInterfaceV1.SequentialState.regs st
            let mS ← field ``Sail.ConcurrencyInterfaceV1.SequentialState.mem st
            let eS ← field ``Sail.ConcurrencyInterfaceV1.SequentialState.events st
            pure (args.size == 11 && !(args[3]! == rS && args[6]! == mS && args[10]! == eS))
          else pure false
        let savedF ← Lean.Elab.Term.saveState
        let savedMsgs := (← getThe Core.State).messages
        let fErrsBefore := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                                |>.length
        let fran ← if visiblyWrites then pure false else
          try Lean.Elab.Term.withoutErrToSorry (Lean.Elab.Term.runTactic fmv.mvarId! ftac .term);
              pure true
          catch _ => pure false
        let fErrsAfter := (← getThe Core.State).messages.toList.filter (·.severity == .error)
                               |>.length
        let fpTry ← instantiateMVars fmv
        let fok := fran && fErrsAfter == fErrsBefore && !fpTry.hasSorry && !fpTry.hasMVar
        -- a failed corollary attempt must leave no messages behind (it is optional, the main lemma
        -- stands)
        unless fok do
          savedF.restore
          modifyThe Core.State fun st => { st with messages := savedMsgs }
        if fok then
          let fp ← instantiateMVars fmv
          unless fp.hasSorry || fp.hasMVar do
            let fmotive ← withLocalDeclD `b bodyTy fun b => do mkLambdaFVars #[b] (← fstmtOf b)
            let fpf ← mkAppM ``Eq.mpr #[← mkCongrArg fmotive eqPf, fp]
            let fty ← mkForallFVars xs (← fstmtOf body)
            let fval ← mkLambdaFVars xs fpf
            withOptions (fun o => o.setBool `Elab.async false) <|
              addDecl (.thmDecl
                  { name := frameName, levelParams := [], type := fty,
                    value := ShareCommon.shareCommon fval })
            logInfo m!"interface {frameName}: 3-field frame corollary"
        else logInfo m!"interface {si}: no 3-field frame corollary (a leaf writes regs/mem/events)"
        logInfo m!"interface {si}: form={if closed then "closed-value" else "exists-value"}\
          {if closed && !(stateT == st) then "+state-change" else ""} facts={hyps.size} (all used)"
      pilotLogWrite "logs/driver-finish.txt" "metrics enter"
      let (_, nodes) := (collectNativeNodes r.expr).run {}
      pilotLogWrite "logs/driver-finish.txt" "metrics returned"
      let metrics := s!"unique_expr_nodes={nodes.size}\n"
      IsaWitness.Std.Kit.Pilot.Log.writeFile s!"logs/{nn}.driver-size.txt" metrics
      logInfo m!"standalone steps={stats.steps} cache_hits={stats.cacheHits} \
          native_nodes={nodes.size} total_ms={(← IO.monoMsNow)-start}"
      if (← IO.getEnv "EVAL_DUMP_NATIVE").isSome then
        let preview ← tryCatchRuntimeEx
          (withCurrHeartbeats <| withTheReader Core.Context
              (fun c => {c with maxHeartbeats := 2000000}) <|
            withOptions (fun o => o.set `pp.maxSteps (5000 : Nat) |>.set `pp.maxDepth (16 : Nat)) <|
              pure (toString (← ppExpr r.expr)))
          (fun _ => pure "Native preview exceeded its diagnostic budget.")
        IsaWitness.Std.Kit.Pilot.Log.writeFile s!"logs/{nn}.driver-nf.txt" preview
      else
        IsaWitness.Std.Kit.Pilot.Log.writeFile s!"logs/{nn}.driver-nf.txt"
            s!"Native declaration: {nn}\n{metrics}Full rendering disabled; set EVAL_DUMP_NATIVE \
                for a bounded preview.\n"
      pilotLogWrite "logs/driver-finish.txt" "command returned"

/-- lever 1: drive_spec plus the generated behaviour-level interface lemma `S` (value + frame). -/
@[command_elab driveInterfaceCmd] def elabDriveInterface : CommandElab := fun stx => do
  let `(drive_interface $ni:ident, $ti:ident, $si:ident : $t:term) := stx | throwUnsupportedSyntax
  let ns ← getCurrNamespace
  interfaceNameRef.set (some (ns ++ si.getId))
  try
    elabDrive (← `(drive_spec $ni, $ti : $t))
  finally
    interfaceNameRef.set none

end IsaWitness.Std.Kit.Stepping

end
