module
public import Lean
@[expose] public section
/-!
# Record once, replay many: a rule table driven depth-first

A proof search of the shape `repeat' first | t0 | t1 | ... | tn` (or its backtracking variant)
is run once, in the generator's record step, and the index of the alternative used at each goal,
in depth-first order, is written into the generated source as a literal script. The landed proof
then replays the script: at each goal it runs exactly the recorded alternative, never a search,
and fails loudly when that alternative fails or the script length does not match the proof.

- `walkRecord` records. `OnStuck.fail` backtracks over alternatives and fails when none applies
  (a complete proof search). `OnStuck.keep` leaves the goal open, as `repeat'` does, and records
  the sentinel `as.size` so that replay stops at the same goal.
- `walkReplay` replays. A `FastRule` gives an alternative of the shape
  `ev_head-style test; refine rule .. ?_ (fun _ => ?_)` a direct MetaM construction (the rule's
  binders as metavariables, solved by unifying its conclusion with the goal), with the same
  goals in the same order. This skips elaborating the `refine` syntax, which dominates replay.
- Every alternative runs without error recovery (`withoutRecover`), so a failing branch inside
  an alternative is a failure, never a silent `sorry`. The record step rejects a proof term that
  mentions `sorryAx`.

The tactics `rec_first`, `rec_repeat` and `replay_first` wrap these over a literal tactic list.
Tables with fast paths use the meta functions directly.
-/

namespace IsaWitness.Replay

open Lean Meta Elab Tactic

/-- A replay fast path for one alternative of a rule table. The alternative at `idx`, when it is
`<head test>; refine rule _ .. ?_ (fun _ => ?_) ..`, builds the same application directly. -/
structure FastRule where
  /-- The alternative's index in the table. -/
  idx : Nat
  /-- The head test: the goal's last argument (under `ExceptT.run` when `isRun`) has head `head`. -/
  isRun : Bool
  head : Name
  /-- The rule lemma applied to its fixed leading arguments. -/
  rule : MetaM Expr
  /-- The `?_` goals as (binder position counted from the end, binders each one introduces). -/
  goals : List (Nat × Nat)

/-- The program `p` of a goal `P .. p` or `P .. (ExceptT.run p)`, and whether it is under `run`. -/
meta def goalProgram? (t : Expr) : Option (Expr × Bool) := do
  let p0 ← t.getAppArgs.back?
  let isRun := p0.getAppFn.constName? == some ``ExceptT.run
  return (if isRun then p0.getAppArgs.back!.consumeMData else p0, isRun)

/-- Runs `r` on `g`. Returns the goals in the order `refine` creates them, or `none` when the
goal's shape differs (the caller then runs the alternative's tactic). -/
meta def FastRule.run (r : FastRule) (g : MVarId) : MetaM (Option (List MVarId)) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (p, isRun) := goalProgram? t | return none
    unless isRun == r.isRun && p.getAppFn.constName? == some r.head do return none
    let h ← r.rule
    let (xs, bis, concl) ← forallMetaTelescope (← inferType h)
    unless ← isDefEq concl t do return none
    let goalIdx := r.goals.map (fun (i, _) => xs.size - 1 - i)
    for j in [0:xs.size] do
      if goalIdx.contains j then continue
      let m := xs[j]!.mvarId!
      if ← m.isAssigned then continue
      -- as `refine` would: synthesize an instance binder; anything else unsolved means the shape
      -- differs, so the caller runs the tactic
      unless bis[j]! == .instImplicit do return none
      let some inst ← synthInstance? (← instantiateMVars (← m.getType)) | return none
      unless ← isDefEq xs[j]! inst do return none
    let mut out := []
    for (i, n) in r.goals do
      let x := xs[xs.size - 1 - i]!
      let ty ← instantiateMVars (← inferType x)
      let ty ← if n == 0 then pure ty else
        forallBoundedTelescope ty (some n) fun ys b => do mkForallFVars ys b.headBeta
      let gx ← mkFreshExprSyntheticOpaqueMVar ty
      x.mvarId!.assign gx
      let (_, g') ← gx.mvarId!.introN n
      out := out ++ [g']
    g.assign (← instantiateMVars (mkAppN h xs))
    return some out

/-- The two-goal bind shape `refine rule .. ?_ (fun _ => ?_)` on `Bind.bind`. -/
meta def FastRule.bind (idx : Nat) (isRun : Bool) (rule : MetaM Expr) : FastRule :=
  { idx, isRun, head := ``Bind.bind, rule, goals := [(1, 0), (0, 1)] }

/-- What the record step does at a goal no alternative closes or steps. -/
inductive OnStuck where
  /-- Fail, so the enclosing alternative is backtracked (a complete proof search). -/
  | fail
  /-- Leave the goal open, as `repeat'` does; the script records the sentinel `as.size`. -/
  | keep
  deriving BEq, Inhabited

/-- Runs alternative `k` of `as` on `g` alone, without error recovery; the goals it leaves. -/
meta def runAlt (as : Array Syntax) (k : Nat) (g : MVarId) : TacticM (List MVarId) := do
  setGoals [g]
  withoutRecover (evalTactic as[k]!)
  getUnsolvedGoals

/-- Record step: depth-first over the goals, the first alternative that applies at each goal is
appended to `rec`. The script entries of an alternative that is backtracked (its own step
failed, or with `OnStuck.fail` one of its subgoals failed) are removed again: `saveState` does
not roll back the `IO.Ref`. `note` sees each goal no alternative applies to (diagnostics). -/
meta partial def walkRecord (as : Array Syntax) (stuck : OnStuck) (g : MVarId)
    (rec : IO.Ref (Array Nat)) (note : MVarId → TacticM Unit := fun _ => pure ()) :
    TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  for i in [0:as.size] do
    let s ← saveState
    let n0 := (← rec.get).size
    try
      let gs ← runAlt as i g
      rec.modify (·.push i)
      let mut out := []
      for g' in gs do out := out ++ (← walkRecord as stuck g' rec note)
      return out
    catch _ =>
      s.restore
      rec.modify (·.shrink n0)
  note g
  match stuck with
  | .fail => throwError "replay record: no alternative applies to{indentExpr (← g.getType)}"
  | .keep => rec.modify (·.push as.size); return [g]

/-- Replay step: the next script entry is run at each goal, depth-first; never a search. The
sentinel `as.size` leaves the goal open (a recorded `OnStuck.keep`). -/
meta partial def walkReplay (as : Array Syntax) (g : MVarId) (script : IO.Ref (List Nat))
    (fast : Array FastRule := #[]) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let k :: rest := (← script.get) | throwError "replay: script exhausted"
  script.set rest
  if k == as.size then return [g]
  if k > as.size then throwError "replay: index {k} outside the table ({as.size} alternatives)"
  let gs ← match ← (match fast.find? (·.idx == k) with
      | some fr => fr.run g
      | none => pure none) with
    | some gs => pure gs
    | none => runAlt as k g
  let mut out := []
  for g' in gs do out := out ++ (← walkReplay as g' script fast)
  return out

/-- Records on every open goal in order, as `all_goals` would (one script, the goals' walks
concatenated), and returns the script and the goals left open. Fails when a proof term built so
far mentions `sorryAx`. -/
meta def record (as : Array Syntax) (stuck : OnStuck) : TacticM (Array Nat × List MVarId) := do
  let gs0 ← getUnsolvedGoals
  if gs0.isEmpty then throwError "replay record: no goals"
  let rec ← IO.mkRef #[]
  let mut out := []
  for g in gs0 do out := out ++ (← walkRecord as stuck g rec)
  for g in gs0 do
    if (← instantiateMVars (mkMVar g)).hasSorry then throwError "replay record: proof uses sorry"
  return (← rec.get, out)

/-- Replays `script` on every open goal in order (as `record` walked them); fails unless the
script is used up exactly. -/
meta def replay (as : Array Syntax) (script : List Nat) (fast : Array FastRule := #[]) :
    TacticM (List MVarId) := do
  let r ← IO.mkRef script
  let mut out := []
  for g in ← getUnsolvedGoals do out := out ++ (← walkReplay as g r fast)
  unless (← r.get).isEmpty do throwError "replay: script longer than the proof"
  return out

/-- The script as the literal `replay_first` takes. -/
meta def scriptLit (ks : Array Nat) : String :=
  "#[" ++ ", ".intercalate (ks.toList.map toString) ++ "]"

/-- `rec_first [t0, .., tn]`: complete proof search over the alternatives (backtracking), the
recorded script printed as `replay: #[..]`. Generator record step only. -/
syntax (name := recFirst) "rec_first " "[" sepBy1(tacticSeq, ", ") "]" : tactic
/-- `rec_repeat [t0, .., tn]`: `repeat' first | t0 | .. | tn`, the recorded script printed as
`replay: #[..]`. Generator record step only. -/
syntax (name := recRepeat) "rec_repeat " "[" sepBy1(tacticSeq, ", ") "]" : tactic
/-- `replay_first #[k, ..] [t0, .., tn]`: replays a recorded script over the alternatives. -/
syntax (name := replayFirst) "replay_first " "#[" num,* "]" "[" sepBy1(tacticSeq, ", ") "]" :
  tactic

meta def recordTac (stx : Syntax) (stuck : OnStuck) : TacticM Unit := do
  let (ks, gs) ← record stx[2].getSepArgs stuck
  logInfo m!"replay: {scriptLit ks}"
  setGoals gs

@[tactic recFirst] meta def evalRecFirst : Tactic := fun stx => recordTac stx .fail
@[tactic recRepeat] meta def evalRecRepeat : Tactic := fun stx => recordTac stx .keep
@[tactic replayFirst] meta def evalReplayFirst : Tactic := fun stx => do
  let ks := stx[2].getSepArgs.toList.map (·.isNatLit?.getD 0)
  setGoals (← replay stx[5].getSepArgs ks)

/-! ## Scripts keyed by declaration (`#replay_table`, `rec_named`, `replay_named`)

For generator commands that take `by <tactic>` and elaborate many declarations (l6-2's RNamed,
D679), the script is looked up by the name of the declaration being elaborated rather than
written inline. The record step logs `replay_entry (decl, #[..])`. The generator collects the
entries and emits `#replay_table tag [(decl, #[..]), ..]` before the commands. **The emitter sorts
the entries by declaration name**, so the generated text does not depend on elaboration order and
regeneration is byte-identical (C11). The table is a map, so entry order never affects replay.
A key may be loaded once, and a missing key is an error at replay. `tag` names a fast-rule table
registered by tooling with `meta initialize registerFast `tag rules`. The table lives for the one
file being elaborated (one module per process). -/

/-- Fast-rule tables by tag. -/
meta initialize fastTables : IO.Ref (Std.HashMap Name (Array FastRule)) ← IO.mkRef {}

/-- Registers the fast rules of a family under `tag` (call from a `meta initialize` in tooling). -/
meta def registerFast (tag : Name) (rules : Array FastRule) : IO Unit :=
  fastTables.modify (·.insert tag rules)

/-- The loaded scripts: declaration name to (fast-rule tag, script). -/
meta initialize scriptTable : IO.Ref (Std.HashMap Name (Name × List Nat)) ← IO.mkRef {}

/-- `#replay_table tag [(decl, #[k, ..]), ..]`: loads recorded scripts (generated text). -/
syntax (name := replayTable)
  "#replay_table " ident " [" ("(" ident ", " "#[" num,* "]" ")"),* "]" : command

@[command_elab replayTable] meta def elabReplayTable : Command.CommandElab := fun stx => do
  let tag := stx[1].getId
  for e in stx[3].getSepArgs do
    let d := e[1].getId
    let ks ← e[4].getSepArgs.toList.mapM fun k => match k.isNatLit? with
      | some n => pure n
      | none => throwErrorAt k "#replay_table: expected a numeral"
    if (← scriptTable.get).contains d then throwErrorAt e[1] "#replay_table: {d} loaded twice"
    scriptTable.modify (·.insert d (tag, ks))

/-- The declaration being elaborated, the key of `rec_named` / `replay_named`. -/
meta def currentDecl : TacticM Name := do
  let some n ← Term.getDeclName? | throwError "replay: no declaration name to key the script"
  -- private declarations key by their user name (one file cannot hold both forms of a name)
  return ((privateToUserName? n).getD n).eraseMacroScopes

/-- `rec_named [t0, .., tn]`: `rec_repeat`, logging `replay_entry (decl, #[..])`. -/
syntax (name := recNamed) "rec_named " "[" sepBy1(tacticSeq, ", ") "]" : tactic
/-- `rec_named_first [t0, .., tn]`: `rec_first` (complete search), logging the same entry. -/
syntax (name := recNamedFirst) "rec_named_first " "[" sepBy1(tacticSeq, ", ") "]" : tactic
/-- `replay_named [t0, .., tn]`: replays the script `#replay_table` loaded for this
declaration, with its table's fast rules. -/
syntax (name := replayNamed) "replay_named " "[" sepBy1(tacticSeq, ", ") "]" : tactic

meta def recordNamed (stx : Syntax) (stuck : OnStuck) : TacticM Unit := do
  let d ← currentDecl
  let (ks, gs) ← record stx[2].getSepArgs stuck
  logInfo m!"replay_entry ({d}, {scriptLit ks})"
  setGoals gs

@[tactic recNamed] meta def evalRecNamed : Tactic := fun stx => recordNamed stx .keep
@[tactic recNamedFirst] meta def evalRecNamedFirst : Tactic := fun stx => recordNamed stx .fail
@[tactic replayNamed] meta def evalReplayNamed : Tactic := fun stx => do
  let d ← currentDecl
  let some (tag, ks) := (← scriptTable.get)[d]? | throwError "replay_named: no script for {d}"
  let some fast := (← fastTables.get)[tag]? | throwError "replay_named: no fast-rule table {tag}"
  setGoals (← replay stx[2].getSepArgs ks fast)

/-- The empty fast-rule table, for families without fast rules. -/
meta initialize registerFast `none #[]

end IsaWitness.Replay
