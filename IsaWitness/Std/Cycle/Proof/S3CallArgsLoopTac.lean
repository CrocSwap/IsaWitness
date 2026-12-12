module
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public meta import IsaWitness.Std.Kit.LiftableCheck
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

/-! # `ca_cases_loop`: the census `CallArgs` stepper with the SIMD structure loop rules (decision 239)

`ca_loop` steps the program structurally (stopping at the `ca_step` rule heads) to a SIMD structure loop head
(`structureTransfers`, `structureElements`, `structureRegisters`, `transferLoopProg`), applies its entry rule,
and closes the entry guard's element-access obligations at once. Only the continuation is left to the stepper.
`ca_cases_loop` is `ca_cases` with `ca_loop` tried first.
-/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
set_option autoImplicit false

/-- Close the entry guard's element-access obligations (or their vacuous load/store side). -/
macro "ca_lanecalls" : tactic => `(tactic| first
  | (intro hl; cases hl)
  | (intro _ s hG a; ca_red; first | exact trivial | (split_ands; ca_mem))
  | (intro _ s hG a x; ca_red; first | exact trivial | (split_ands; ca_mem)))

open Lean Meta Elab Tactic in
/-- At a SIMD structure loop head (reached by structural stepping that stops at the census rule heads), apply its
entry rule and close the entry obligations. -/
elab "ca_loop" : tactic => withMainContext do
  let env ← getEnv
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.getAppFn.isConstOf ``Prog.CallArgs do throwError "ca_loop: not a CallArgs goal"
  let args := target.getAppArgs
  let p0 := (← instantiateMVars args.back!).headBeta
  let isLoop (h : Name) : Bool :=
    h == ``LdstKit.structureTransfers || h == ``LdstKit.structureElements || h == ``LdstKit.structureRegisters ||
      h == ``LdstKit.transferLoopProg
  let p ← IsaWitness.Std.UserView.LiftableCheck.step p0 (stop := fun h => isLoop h || (caRule env h).isSome)
  let some h := p.getAppFn.constName? | throwError "ca_loop: no head"
  unless isLoop h do throwError "ca_loop: head {h} is not a structure loop"
  let updated ← goal.replaceTargetDefEq (mkAppN target.getAppFn (args.pop.push p))
  replaceMainGoal [updated]
  if h == ``LdstKit.structureTransfers then
    evalTactic (← `(tactic| refine ca_structureTransfersG _ _ _ _ ?_ _ _ _ _ ?_))
  else if h == ``LdstKit.structureElements then
    evalTactic (← `(tactic| refine ca_structureElementsG _ _ _ _ ?_ _ _ _ _ ?_))
  else if h == ``LdstKit.structureRegisters then
    evalTactic (← `(tactic| refine ca_structureRegistersG _ _ _ _ ?_ _ _ _ _ ?_))
  else
    evalTactic (← `(tactic| refine ca_transferLoopProgG _ _ _ _ _ _ ?_ _ ?_))
  -- the entry obligation must close here; the continuation goal is left to the stepper
  evalTactic (← `(tactic| focus
    (try unfold TransferCallsOK)
    (try split)
    all_goals (refine ⟨?_, ?_⟩ <;> ca_lanecalls)))

/-- `ca_cases` with the structure-loop entry rule tried first. -/
macro "ca_cases_loop" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_loop | ca_step | ca_call | ca_kont | (intro _) | split | contradiction | ca_delta)))

end IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
