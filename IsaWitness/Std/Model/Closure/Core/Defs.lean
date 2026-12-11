/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import ArmFull
public meta import Lean

public section

/-!
# Program properties closed under the ArmFull constructs

A property `P` of Sail programs is `Closed` when it holds for `pure`, `throw`, the Sail library
primitives (register read, event log, choice oracle, byte read/write) and is preserved by `bind`.
Every such property then holds for each construct the ArmFull translation emits: `ite`/`dite`/`map`,
ExceptT early-return blocks, `IntRange` and list loops, fuel-bounded while/until loops, `assert`,
`internal_pick_at`, `undefined_range_at`, multi-byte writes and `sail_mem_write`. The memory read
primitive is the logged `sail_mem_read` (its event names the bytes read), so read-footprint properties are
`Closed` too; a property that also holds for unlogged byte reads adds `readByte` rules itself.
Register writes are left to each property (they are where properties differ).

Tactics (all keyed on program constructs or Sail library primitives, never on a specification function):
* `prop_heads C` / `prop_prims C`: one head-directed step for the property with closure proof `C`;
* `ev_cases`, `ev_casesOn`: split a `match`/`casesOn`/`rec` program on its discriminant;
* `ev_known pfx`: close a call `f args` with the generated lemma `pfx.f`;
* `ev_unfold_head`: unfold a called `ArmFull.Functions` definition;
* `#prop_gen root holds pfx by tac`: prove `pfx.f : holds @f` for every monadic `ArmFull.Functions`
  definition reachable from `root`, callees first, each at `maxHeartbeats 200000` with synchronous
  elaboration. A function `tac` cannot close is an error.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure
set_option autoImplicit false

abbrev St := SequentialState Regs oracleChoiceSource
abbrev M := SailM

/-- A program property closed under `pure`, `bind`, `throw` and the Sail library primitives. -/
structure Closed (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event), P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel), P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type} (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  writeByte : ∀ (a : Nat) (v : BitVec 8), P (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit)
  /-- exception handling (`sailTryCatch`: the instruction-level handler of `ExecuteA64`/`ExecuteA32`/`ExecuteT32`) -/
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)

section Generic
variable {P : ∀ {α : Type}, M α → Prop} (C : Closed P)
include C

end Generic

/-! ## Statements over curried functions -/

/-- `AllT.holds P f`: `P` holds for every full application of `f`. -/
class AllT (P : ∀ {α : Type}, M α → Prop) (τ : Sort _) where
  holds : τ → Prop

instance allBase (P : ∀ {α : Type}, M α → Prop) {α : Type} : AllT P (M α) := ⟨P⟩
instance allPi (P : ∀ {α : Type}, M α → Prop) {α : Sort _} {γ : α → Sort _} [∀ a, AllT P (γ a)] :
    AllT P ((a : α) → γ a) :=
  ⟨fun f => ∀ a, AllT.holds (P := P) (f a)⟩

open Lean Elab Term Meta in
/-- `prop_stmt% f P`: the statement `∀ x₁ … xₙ, P (f x₁ … xₙ)` over all of `f`'s binders (no instance
search, so its size is linear in the arity). -/
elab "prop_stmt% " f:term:max P:term:max : term => do
  let f ← elabTerm f none
  let P ← elabTerm P none
  let f ← instantiateMVars f
  forallTelescope (← inferType f) fun xs _ => do
    let body ← mkAppM' P #[mkAppN f xs]
    mkForallFVars xs body

/-! ## Tactics -/

/-- Tree size of `e`, counting at most `cap` nodes (a shared DAG can be exponentially larger as a tree). -/
meta partial def sizeUpTo (cap : Nat) (e : Lean.Expr) : Nat :=
  go e 0
where
  go (e : Lean.Expr) (n : Nat) : Nat :=
    if n ≥ cap then n else
    match e with
    | .app f a => go a (go f (n + 1))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t (n + 1))
    | .letE _ t v b _ => go b (go v (go t (n + 1)))
    | .mdata _ b | .proj _ _ b => go b (n + 1)
    | _ => n + 1

open Lean Elab Tactic Meta in
/-- The program `p` of a goal `P p` or `P (ExceptT.run p)`, and the goal's parts. -/
meta def goalProgram (t : Expr) : MetaM (Expr × Expr × Bool) := do
  let some p0 := t.getAppArgs.back? | throwError "not a program property"
  let isRun := p0.getAppFn.constName? == some ``ExceptT.run
  let p := if isRun then p0.getAppArgs.back!.consumeMData else p0
  return (p0, p, isRun)

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program (under `ExceptT.run` when `run` is given) has head constant `f`. -/
elab "ev_head " run:("run ")? f:ident : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let (_, p, isRun) ← goalProgram t
  if run.isSome != isRun then throwError "run mismatch"
  let n ← resolveGlobalConstNoOverload f
  unless p.getAppFn.constName? == some n do throwError "head mismatch"

open Lean Elab Tactic Meta in
/-- Unfold the head constant of the goal's program when it is a Sail specification function. -/
elab "ev_unfold_head" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let (_, p, _) ← goalProgram t
  let some n := p.getAppFn.constName? | throwError "no head constant"
  unless (`ArmFull.Functions).isPrefixOf n do throwError "head {n} is not a Sail function"
  evalTactic (← `(tactic| unfold $(mkIdent n):ident))

open Lean Elab Tactic Meta in
/-- Case-split a `match` program on its first discriminant (generalizing a non-variable). -/
elab "ev_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let some app ← matchMatcherApp? p | throwError "not a match"
  -- closed small discriminants (e.g. a Sail constant `SPEMaxRecordSize : Nat := 64` against literal patterns):
  -- reduce the match at default transparency instead of case-splitting a numeric type
  if app.discrs.all (fun d => !d.hasFVar && !d.hasMVar && sizeUpTo 200 d < 200) then
    if let Lean.Meta.ReduceMatcherResult.reduced e ← withTransparency .default (Lean.Meta.reduceMatcher? p) then
      let (p0, _, isRun) ← goalProgram t
      let e := e.headBeta
      let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
      replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]
      return
  let d := app.discrs[0]!
  if d.isFVar then
    let subgoals ← g.cases d.fvarId!
    replaceMainGoal (subgoals.toList.map (·.mvarId))
  else if (← isConstructorApp (← whnfR d)) || d.isRawNatLit || d.isAppOf ``OfNat.ofNat then
    evalTactic (← `(tactic| dsimp -zeta only))
  else
    let (fvs, g') ← g.generalize #[{ expr := d }]
    let subgoals ← g'.cases fvs[0]!
    replaceMainGoal (subgoals.toList.map (·.mvarId))

open Lean Elab Tactic Meta in
/-- Case-split a `casesOn`/`rec` program on its major premise; iota-reduce it once that is a constructor. -/
elab "ev_casesOn" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let majorIdx ← if isCasesOnRecursor (← getEnv) n then do
      let ind ← getConstInfoInduct n.getPrefix
      pure (ind.numParams + 1 + ind.numIndices)
    else match (← getEnv).find? n with
      | some (.recInfo r) => pure (r.numParams + r.numMotives + r.numMinors + r.numIndices)
      | _ => throwError "not casesOn/rec"
  let args := p.getAppArgs
  unless majorIdx < args.size do throwError "partial casesOn"
  let major := args[majorIdx]!
  if (← isConstructorApp (← whnfR major)) then
    -- iota-reduce the eliminator in place (dsimp does not reduce a raw `.rec`)
    let p' ← whnfCore (mkAppN f (args.set! majorIdx (← whnfR major)))
    if p' == p then throwError "no iota progress"
    let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push p') else p'
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]
    return
  let (fvs, g') ← g.generalize #[{ expr := major }]
  let subgoals ← g'.cases fvs[0]!
  replaceMainGoal (subgoals.toList.map (·.mvarId))

open Lean Elab Tactic Meta in
/-- Restate `P p` for an ExceptT program `p` (its `.run` reduced away) as `P (ExceptT.run p)`. -/
elab "ev_asrun" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some p := t.getAppArgs.back? | throwError "not a program property"
  if p.getAppFn.constName? == some ``ExceptT.run then throwError "already run"
  let pt ← whnfR (← instantiateMVars (← inferType p))
  let some (ε, α) := (match pt.getAppFn.constName?, pt.getAppArgs with
      | some ``ExceptT, #[ε, _, α] => some (ε, α)
      | _, _ => none) | throwError "not an ExceptT program"
  let runP ← mkAppOptM ``ExceptT.run #[ε, none, α, p]
  let newT := mkAppN t.getAppFn (t.getAppArgs.pop.push runP)
  unless ← isDefEq newT t do throwError "restating failed"
  replaceMainGoal [← g.replaceTargetDefEq newT]

open Lean Elab Tactic Meta in
/-- Close a call `f args` with the generated lemma `pfx.f` when one exists. -/
elab "ev_known " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let lem := pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let pf := mkAppN (mkConst lem f.constLevels!) p.getAppArgs
  unless ← isDefEq (← inferType pf) t do throwError "lemma type mismatch for {n}"
  g.assign pf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Succeeds iff the goal's program is a call of a well-founded `f._unary` (a recursive Sail function's wrapper
after `delta`). -/
elab "ev_head_unary" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let (_, p, _) ← goalProgram t
  let some n := p.getAppFn.constName? | throwError "no head"
  unless n.getString! == "_unary" do throwError "not _unary"

open Lean Elab Tactic Meta in
/-- A beta-redex program `(fun x => b) a` (a bind continuation applied to its value): beta-reduce it in place,
so no primitive rule unifies against it (that unfolds the whole program). -/
elab "ev_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  unless p.getAppFn.isLambda do throwError "not a beta-redex"
  let p' := p.headBeta
  let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push p') else p'
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.pop.push p0'))]

open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "ev_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``Closed 1 do throwError "not a Closed proof"
  let pf := mkAppN (mkConst ``Closed.pure) #[cTy.appArg!, cE, p.getArg! 2, p.getArg! 3]
  g.assign pf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- A call of a local join point `jp args`, closed by its hypothesis `∀ xs, P (jp xs)`. -/
elab "ev_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← goalProgram t
  let f := p.getAppFn
  unless f.isFVar do throwError "head is not local"
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let pf := mkAppN d.toExpr p.getAppArgs
    let ok ← try
        let ty ← inferType pf
        isDefEq ty t
      catch _ => pure false
    if ok then
      g.assign pf
      replaceMainGoal []
      return
  throwError "no hypothesis for the local call"

open Lean Elab Command Meta in
/-- Callee-first (postorder) order of the frozen model functions reachable from `root`. -/
meta def callOrder (env : Environment) (root : Name) : Array Name := Id.run do
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  let mut stack : Array (Name × Bool) := #[(root, false)]
  while h : stack.size > 0 do
    let (n, done) := stack.back
    stack := stack.pop
    if done then order := order.push n; continue
    if seen.contains n then continue
    seen := seen.insert n
    stack := stack.push (n, true)
    if let some (.defnInfo d) := env.find? n then
      for c in d.value.getUsedConstants do
        if (`ArmFull.Functions).isPrefixOf c && !seen.contains c then stack := stack.push (c, false)
  return order

open Lean Elab Command Meta in
/-- Is `n` a monadic program (its result type after all binders is an `EStateM` program)? -/
meta def isMonadicFn (n : Name) : CommandElabM Bool := do
  let some ci := (← getEnv).find? n | return false
  liftTermElabM do
    forallTelescope ci.type fun _ r => do
      let r ← whnfR r
      return r.getAppFn.constName? == some ``EStateM

open Lean Elab Command Meta in
/-- Monadic dependency level of each monadic function in `order` (callee-first): 0 when its body reaches no
other monadic function, else one more than the deepest monadic function its body reaches (directly or
through pure helpers). A function's generated proof uses only lemmas of strictly lower levels. -/
meta def monadicLevelsDeps (order : Array Name) : CommandElabM (Array (Name × Nat × Array Name)) := do
  let env ← getEnv
  let mut monadic : NameSet := {}
  for n in order do
    if ← isMonadicFn n then monadic := monadic.insert n
  -- `reach[n]` for a pure helper `n`: the monadic functions its body reaches through pure helpers
  let mut reach : Std.HashMap Name (Array Name) := {}
  let mut level : Std.HashMap Name Nat := {}
  let mut out : Array (Name × Nat × Array Name) := #[]
  for n in order do
    let mut r : Array Name := #[]
    if let some (.defnInfo d) := env.find? n then
      for c in d.value.getUsedConstants do
        if c == n || !(`ArmFull.Functions).isPrefixOf c then continue
        if monadic.contains c then r := r.push c
        else if let some rc := reach[c]? then r := r ++ rc
    let deps := r.toList.eraseDups.toArray
    if monadic.contains n then
      let l := deps.foldl (fun acc c => match level[c]? with | some k => max acc (k+1) | none => acc) 0
      level := level.insert n l
      out := out.push (n, l, deps)
    else
      reach := reach.insert n deps
  return out

open Lean Elab Command Meta in
/-- `monadicLevelsDeps` without the dependency lists. -/
meta def monadicLevels (order : Array Name) : CommandElabM (Array (Name × Nat)) := do
  return (← monadicLevelsDeps order).map fun (n, l, _) => (n, l)

/-- Stage plan over level counts: a level with more than `small` functions is its own stage, split into
`⌈count / big⌉` parallel parts; runs of smaller consecutive levels share one unsplit stage of at most
`small` functions. Each entry is `(lowest level, highest level, parts)`. -/
meta def stagePlan (counts : Array Nat) (small big : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut stages : Array (Nat × Nat × Nat) := #[]
  let mut cur : Option (Nat × Nat) := none
  let mut tot := 0
  for k in [0:counts.size] do
    let n := counts[k]!
    if n > small then
      if let some (lo, hi) := cur then stages := stages.push (lo, hi, 1)
      cur := none; tot := 0
      stages := stages.push (k, k, (n + big - 1) / big)
    else if tot + n > small then
      if let some (lo, hi) := cur then stages := stages.push (lo, hi, 1)
      cur := some (k, k); tot := n
    else
      cur := some ((cur.map (·.1)).getD k, k); tot := tot + n
  if let some (lo, hi) := cur then stages := stages.push (lo, hi, 1)
  return stages

open Lean Elab Command Meta in
/-- Monadic levels and stage plan for `root` (see `monadicLevels`, `stagePlan`). -/
meta def rootPlan (root : Name) (small big : Nat) :
    CommandElabM (Array (Name × Nat) × Array (Nat × Nat × Nat)) := do
  let levels ← monadicLevels (callOrder (← getEnv) root)
  let depth := levels.foldl (fun acc (_, l) => max acc (l+1)) 0
  let counts := levels.foldl (fun (acc : Array Nat) (_, l) => acc.modify l (· + 1)) (Array.replicate depth 0)
  return (levels, stagePlan counts small big)

open Lean Elab Command in
/-- Print the stage plan for parallel generation over `root`: one line `stage i: levels lo..hi parts p`
per stage. A module for any part of stage `i` imports every module of stage `i - 1`. -/
elab "#prop_gen_plan " root:ident small:num big:num : command => do
  let (levels, plan) ← rootPlan root.getId small.getNat big.getNat
  let lines := plan.toList.zipIdx.map fun ((lo, hi, p), i) => s!"stage {i}: levels {lo}..{hi} parts {p}"
  logInfo m!"#prop_gen_plan {root.getId}: {levels.size} monadic functions, {plan.size} stages\n{"\n".intercalate lines}"

/-- Shard `(stage, part)` of every function under a stage plan: a stage's levels, a split level dealt
round-robin over its parts (the assignment `#prop_gen_stage` uses). -/
meta def shardOf (levels : Array (Lean.Name × Nat)) (plan : Array (Nat × Nat × Nat)) : Std.HashMap Lean.Name (Nat × Nat) := Id.run do
  let mut out : Std.HashMap Lean.Name (Nat × Nat) := {}
  let mut rank : Std.HashMap Nat Nat := {}
  for (n, l) in levels do
    let some (stage, (_, _, parts)) := plan.toList.zipIdx.find? (fun ((lo, hi, _), _) => lo ≤ l && l ≤ hi) |>.map
        (fun (e, i) => (i, e)) | continue
    let r := rank.getD l 0
    rank := rank.insert l (r + 1)
    out := out.insert n (stage, r % parts)
  return out

open Lean Elab Command in
/-- Exact module dependencies of `#prop_gen_plan root small big`: one line `shard S P: S1.P1 S2.P2 ...` per part,
listing the parts that hold the lemmas of the monadic functions its functions call (directly or through pure
helpers). A part needs only those modules; their own imports bring the rest. -/
elab "#prop_gen_deps " root:ident small:num big:num : command => do
  let deps ← monadicLevelsDeps (callOrder (← getEnv) root.getId)
  let levels := deps.map fun (n, l, _) => (n, l)
  let (_, plan) ← rootPlan root.getId small.getNat big.getNat
  let shard := shardOf levels plan
  let mut need : Std.HashMap (Nat × Nat) (Array (Nat × Nat)) := {}
  for (n, _, ds) in deps do
    let some me := shard[n]? | continue
    let mut cur := need.getD me #[]
    for d in ds do
      if let some sd := shard[d]? then
        if sd != me && !cur.contains sd then cur := cur.push sd
    need := need.insert me cur
  let mut lines : Array String := #[]
  for ((_, _, parts), stage) in plan.toList.zipIdx do
    for part in [0:parts] do
      let ds := (need.getD (stage, part) #[]).qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
      lines := lines.push s!"shard {stage} {part}: {" ".intercalate (ds.toList.map fun (a, b) => s!"{a}.{b}")}"
  let top := (shard[root.getId]?).map (fun (a, b) => s!"{a}.{b}") |>.getD "?"
  logInfo m!"#prop_gen_deps {root.getId}: root shard {top}\n{"\n".intercalate lines.toList}"

end IsaWitness.Std.Kit.Closure
