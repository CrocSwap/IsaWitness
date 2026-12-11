/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public meta import IsaWitness.Std.Kit.LiftableCheck
public import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3Narrow

/-!
# S3 (c): a tactic for `ProgSetsSat ReadySet`

For forms whose register updates touch readiness-relevant locations only through `Branchtypetaken` (branches),
`ready_sets_cases` proves `ProgSetsSat ReadySet` for every case program: each update is disjoint from the readiness
reads (decided) and keeps `Branchtypetaken ≠ RESET` (definitionally, or by a concrete non-RESET kind).
-/

open Lean Meta Elab Tactic
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.S3ReadySetsAuto

/-- `readyEqLocs`, exposed, so that disjointness decides at use sites. -/
public def readyEqLocsX : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBool .SPESampleInFlight, .pstate .EL, .pstate .nRW, .field .FeatureImpl,
   .bBitVec_64 .SCR_EL3, .bInt .NUM_PMU_COUNTERS, .field .«__emulator_termination_opcode», .bBitVec_32 .EDESR]

private theorem readyEqLocsX_eq : readyEqLocs = readyEqLocsX := rfl

/-- Introduction for `ReadySet` (not exposed outside `S3Exact`). -/
public theorem readySet_intro {g : State → ArmFull.Regs → ArmFull.Regs} {fp : Footprint}
    (hd : ∀ k ∈ S3Narrow.branchReads ++ readyEqLocsX, ∀ l' ∈ fp, LocAlg.overlap k l' = false)
    (hb : ∀ s r, BttNotReset r → BttNotReset (g s r)) : ReadySet g fp := ⟨readyEqLocsX_eq ▸ hd, hb⟩

/-- Put the program of a `ProgSetsSat` goal in head normal form. -/
elab "sets_head" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.getAppFn.isConstOf ``ProgSetsSat do throwError "sets_head: not a ProgSetsSat goal"
  let args := t.getAppArgs
  let p := args.back!
  let p' ← LiftableCheck.step p
  if p' == p then throwError "sets_head: already in head form"
  replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.pop.push p'))]

/-- `constructor`, only on a `ProgSetsSat` goal. -/
elab "sets_ctor" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  unless t.getAppFn.isConstOf ``ProgSetsSat do throwError "sets_ctor: not a ProgSetsSat goal"
  let some (.str pre c) := t.getAppArgs.back!.getAppFn.constName? | throwError "sets_ctor: no program head"
  unless pre == ``Prog do throwError "sets_ctor: program head is not a constructor"
  evalTactic (← `(tactic| apply $(mkIdent (Name.str ``ProgSetsSat c))))

/-- Close a `ReadySet g fp` goal. -/
macro "ready_set_close" : tactic =>
  `(tactic| (refine readySet_intro (by decide +kernel) (fun _ _ hb => ?_)
             first
               | exact hb
               | (unfold BttNotReset at hb ⊢; exact hb)
               | (unfold BttNotReset; exact fun h => ArmFull.BranchType.noConfusion h)
               | (unfold BttNotReset; simp only [ArmFull.Register.Branchtypetaken.set]; exact fun h => ArmFull.BranchType.noConfusion h)
               | (unfold BttNotReset; split <;> exact fun h => ArmFull.BranchType.noConfusion h)))

macro "ready_sets_step" : tactic =>
  `(tactic| (first
    | sets_ctor
    | ready_set_close
    | (intro _)
    | sets_head
    | split))

/-- `ProgSetsSat ReadySet` over every case of a specification. -/
macro "ready_sets_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' ready_sets_step))

end IsaWitness.Std.Cycle.Proof.S3ReadySetsAuto
