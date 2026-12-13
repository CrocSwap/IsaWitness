module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.Core, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure

set_option hygiene false in
/-- A join point proved once: `B v` from `H v` and `∀ jp, H jp → B jp` (the `ev_jp` proof shape). -/
theorem jpG {β : Sort _} {H B : β → Prop} (v : β) (hv : H v) (h : ∀ jp, H jp → B jp) : B v := h v hv

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- A `let`/`have` program. A program-valued binding (a `do` join point) is proved once: the goal
splits into
`∀ xs, P (v xs)` and the body over an abstract `jp` with that fact as a hypothesis, so sequential
`match`es
do not re-prove the shared continuation in every branch. A value binding is substituted. -/
elab "ev_jp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let .letE _ ty v b _ := p | throwError "not a let"
  let goalOf (e : Expr) : Expr :=
    let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0')
  -- program-valued: the binding's type ends in the program's own type
  let isProg ← forallTelescope ty fun _ r => do
    let pt ← inferType p
    isDefEq r pt
  unless isProg do
    replaceMainGoal [← g.replaceTargetDefEq (goalOf (b.instantiate1 v))]
    return
  let hv ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN v xs))
  let g1 ← mkFreshExprSyntheticOpaqueMVar hv
  let g2ty ← withLocalDeclD `jp ty fun c => do
    let hc ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs))
    withLocalDeclD `hjp hc fun h => do
      mkForallFVars #[c, h] (goalOf (b.instantiate1 c))
  let g2 ← mkFreshExprSyntheticOpaqueMVar g2ty
  -- `jpG v g1 g2`, not `g2 v g1`: instantiating an assigned head mvar beta-reduces it, which
  -- substitutes the join point's body for every use of `jp`/`hjp` (exponential in the number of
  -- nested join points)
  let H ← withLocalDeclD `jp ty fun c => do
    mkLambdaFVars #[c] (← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs)))
  let B ← withLocalDeclD `jp ty fun c => do mkLambdaFVars #[c] (goalOf (b.instantiate1 c))
  let u ← getLevel ty
  g.assign (mkAppN (mkConst ``jpG [u]) #[ty, H, B, v, g1, g2])
  let (_, g2') ← g2.mvarId!.introNP 2
  let arity ← forallTelescope ty fun xs _ => pure xs.size
  let (_, g1') ← g1.mvarId!.introNP arity
  replaceMainGoal [g1', g2']

set_option hygiene false in
/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "prop_heads " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| prop_heads $C) => `(tactic| first
      | ev_beta
      | ev_pure $C
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine ($C).bind _ _ ?_ (fun _ => ?_))
      | (ev_head ite; refine IsaWitness.Std.Kit.Closure.iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.sailTryCatchG $C _ _ ?_
           (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch;
         refine IsaWitness.Std.Kit.Closure.armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix;
         refine IsaWitness.Std.Kit.Closure.natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite; refine IsaWitness.Std.Kit.Closure.diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine IsaWitness.Std.Kit.Closure.mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ($C).readReg _)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($C).choose _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact ($C).memRead _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
         refine IsaWitness.Std.Kit.Closure.runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine IsaWitness.Std.Kit.Closure.ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine IsaWitness.Std.Kit.Closure.bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine IsaWitness.Std.Kit.Closure.iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite;
         refine IsaWitness.Std.Kit.Closure.diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact IsaWitness.Std.Kit.Closure.pureE $C _)
      | (ev_head run MonadExcept.throw; exact IsaWitness.Std.Kit.Closure.throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact IsaWitness.Std.Kit.Closure.throwE $C _)
      | (ev_head run ExceptT.lift; refine IsaWitness.Std.Kit.Closure.liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine IsaWitness.Std.Kit.Closure.monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine IsaWitness.Std.Kit.Closure.monadLiftE $C _ ?_)
      | (ev_head run liftM; refine IsaWitness.Std.Kit.Closure.monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine IsaWitness.Std.Kit.Closure.mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.Kit.Closure.untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.Kit.Closure.whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.forInIntE $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.forInListE $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine IsaWitness.Std.Kit.Closure.forInIntG $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.Kit.Closure.forInListG $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine IsaWitness.Std.Kit.Closure.runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact IsaWitness.Std.Kit.Closure.throwSME $C _)
      | ev_asrun)

set_option hygiene false in
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "prop_prims " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| prop_prims $C) => `(tactic| first
      | exact ($C).readReg _
      | exact ($C).logEvent _
      | exact ($C).occLabel _
      | exact ($C).chooseAt _ _
      | exact ($C).choose _
      | exact ($C).throw _
      | exact ($C).pure _
      | exact IsaWitness.Std.Kit.Closure.assertG $C _ _
      | exact IsaWitness.Std.Kit.Closure.pickG $C _ _
      | exact IsaWitness.Std.Kit.Closure.rangeG $C _ _ _
      | exact IsaWitness.Std.Kit.Closure.realG $C _
      | exact IsaWitness.Std.Kit.Closure.sqrtG $C _
      | exact ($C).memRead _
      | exact IsaWitness.Std.Kit.Closure.memWriteG $C _
      | exact IsaWitness.Std.Kit.Closure.writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)

set_option hygiene false in
open Lean Elab Command Meta in
/-- Prove `pfx.f : ∀ xs, holds (f xs)` for the monadic functions among `names`, in order. -/
meta def propGenNames (label : MessageData) (names : Array Name) (holds pfx : Ident)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  -- PROP_GEN_SLOW_MS=<ms>: print each function's start and any that takes at least <ms> (stderr,
  -- live)
  let slowMs? := (← IO.getEnv "PROP_GEN_SLOW_MS").bind String.toNat?
  for n in names do
    unless ← isMonadicFn n do continue
    let lem := pfx.getId.eraseMacroScopes ++ n
    if (← getEnv).contains lem then continue
    let fn : TSyntax `ident := mkCIdent n
    let ln : TSyntax `ident := mkIdent (`_root_ ++ lem)
    let stx ← `(command|
      set_option Elab.async false in
      set_option maxRecDepth 100000 in
      set_option maxHeartbeats 200000 in
      set_option synthInstance.maxHeartbeats 200000 in
      set_option synthInstance.maxSize 4096 in
      theorem $ln : prop_stmt% @$fn @$holds := by
        intros
        -- a well-founded definition (`f._unary`): expand to its `WellFounded.Nat.fix` (natFixG)
        -- instead of its equation lemma, whose right side calls `f._unary` again
        first | (delta $fn:ident; ev_head WellFounded.Nat.fix)
                   | (delta $fn:ident; ev_head_unary) | unfold $fn:ident
        ($tac)
        done)
    let before := (← get).messages.toList.length
    let t0 ← IO.monoMsNow
    if slowMs?.isSome then IO.eprintln s!"[prop_gen] start {n}"
    -- no info trees: they would accumulate over the whole batch (GiBs of working set) and are only
    -- used for editor hovers
    withEnableInfoTree false (elabCommand stx)
    if let some ms := slowMs? then
      let dt := (← IO.monoMsNow) - t0
      if dt ≥ ms then IO.eprintln s!"[prop_gen] {n} {dt} ms"
    let msgs := (← get).messages.toList.drop before
    let badAxioms ← if (← getEnv).contains lem then
        liftCoreM do
          let ax ← Lean.collectAxioms lem
          return ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x))
      else pure true
    if msgs.any (·.severity == .error) || badAxioms then
      failed := failed.push n
    else
      ok := ok + 1
  if failed.isEmpty then
    logInfo m!"{label}: proved {ok}; failed 0"
  else
    logError m!"{label}: proved {ok}; failed {failed.size}: {failed.toList.take 40}"

set_option hygiene false in
open Lean Elab Command Meta in
/-- The generator core: prove `pfx.f : ∀ xs, holds (f xs)` for the monadic Sail functions at
positions `[lo, hi)` of the
callee-first order of `root`'s call graph. -/
meta def propGenRun (root holds pfx : Ident) (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq)
       (lo : Nat)
    (hiOpt : Option Nat) : CommandElabM Unit := do
  let order := callOrder (← getEnv) root.getId
  let hi := (hiOpt.getD order.size).min order.size
  propGenNames m!"#prop_gen {root.getId} [{lo}:{hi}] of {order.size}" (order.extract lo hi) holds
      pfx tac

set_option hygiene false in
open Lean Elab Command in
/-- Prove `pfx.f : ∀ xs, holds (f xs)` (`holds` a base property such as `EvFree`) for every monadic
Sail function reachable from `root`, callees first. -/
elab "#prop_gen " root:ident holds:ident pfx:ident " by " tac:tacticSeq : command =>
  propGenRun root holds pfx tac 0 none

set_option hygiene false in
open Lean Elab Command in
/-- `#prop_gen` over positions `[lo, hi)` of the callee-first order (chunked generation over
consecutive
modules, each importing the previous). -/
elab "#prop_gen_slice " root:ident holds:ident pfx:ident lo:num hi:num " by " tac:tacticSeq :
    command =>
  propGenRun root holds pfx tac lo.getNat (some hi.getNat)

set_option hygiene false in
open Lean Elab Command in
/-- Part `part` of stage `stage` of `#prop_gen_plan root small big`: the monadic functions of the
stage's
levels, callee-first; a split level is dealt round-robin over its parts. Every callee lemma comes
from a
lower level, so the module needs only the modules of earlier stages. -/
elab "#prop_gen_stage " root:ident holds:ident pfx:ident small:num big:num stage:num part:num " by "
    tac:tacticSeq : command => do
  let (levels, plan) ← rootPlan root.getId small.getNat big.getNat
  let some (lo, hi, parts) := plan[stage.getNat]?
                                | throwError "#prop_gen_stage: no stage {stage.getNat}"
  unless part.getNat < parts do throwError "#prop_gen_stage: stage {stage.getNat} has {parts} parts"
  let mut rank : Std.HashMap Nat Nat := {}
  let mut names : Array Name := #[]
  for (n, l) in levels do
    if l < lo || l > hi then continue
    let r := rank.getD l 0
    rank := rank.insert l (r + 1)
    if r % parts == part.getNat then names := names.push n
  propGenNames m!"#prop_gen_stage {root.getId} stage {stage.getNat} (levels {lo}..{hi}) part \
      {part.getNat}/{parts}"
    names holds pfx tac

end IsaWitness.Std.Kit.Closure
end
