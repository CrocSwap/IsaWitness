/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public import IsaWitness.ModelIface.Step.TwoRun.CycleEnd
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ReadyRegs
public import IsaWitness.ModelIface.Step.TwoRun.SSAdvanceReads

/-!
# `ModelIface.Step.TwoRun.CycleEndOcc`: the cycle end's draws in both runs (D1678, C6 2a.4b)

`userEnd_occ`: from a state ready for the epilogue, `userEnd` either skips the software-step
bookkeeping (`ShouldAdvanceSS = false`; the state after is `userEndCore`'s, same `choiceOcc`)
or runs `SSAdvance` on `userEndCore`'s state. `SSAdvance` draws even with software step
disabled (`CycleEndRoute`), so equal draw counts come from the reads-frame bridge
`choiceAgree_of_query_requires`: `query_ssAdvance` (`RegisterQuery`) with
`ssAdvance_requires` (`ActionRequires ssReads`, no `NZCV`; `TwoRun.SSAdvanceReads`).
`userEnd_choice_agree`: two runs agreeing on `ShouldAdvanceSS`, on `ssReads` after
`userEndCore`, and on `choiceState`/`choiceOcc` end with equal `choiceState` and `choiceOcc`.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem query_writeReg' [IsaWitness.ModelIface.Step.StepFacts] {α : Type}
    (r : RegisterRef Regs α) (v : α) : RegisterQuery (writeReg r v) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have hr : s.regs = t.regs := congrArg Prod.fst h
  have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
  have hocc : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
  simp only [PreSail.writeReg_apply, queryResult, queryInputs, hr, hcs, hocc]

local macro "q_step'" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | (apply query_writeReg')
    | ev_known_inst IsaWitness.Std.UserView.CycleReads.QueryAuto
    | ev_known_inst IsaWitness.ModelIface.Step.TwoRun.QAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

theorem QAuto.ArmFull.Functions.DebugTarget [IsaWitness.ModelIface.Step.StepFacts] (u : Unit) :
    RegisterQuery (DebugTarget u) := by
  cases u; unfold _root_.ArmFull.Functions.DebugTarget; q_step'

/-- `SSAdvance` depends only on the registers, `choiceState` and `choiceOcc`. -/
theorem query_ssAdvance [IsaWitness.ModelIface.Step.StepFacts] :
    RegisterQuery (SSAdvance ()) := by
  unfold _root_.ArmFull.Functions.SSAdvance; q_step'

/-- Single run: `userEnd` skips `SSAdvance` (state after = `userEndCore`'s) or runs it on
`userEndCore`'s state. -/
theorem userEnd_occ [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    (s u : State) (hready : StepInt.CycleEpilogueReady s)
    (hu : StepInt.userEnd s = .ok () u) :
    (s.regs.ShouldAdvanceSS = false ∧ u = { s with regs := endCoreFn s.regs }) ∨
    (s.regs.ShouldAdvanceSS = true ∧
      SSAdvance () { s with regs := endCoreFn s.regs } = .ok () u) := by
  obtain ⟨idle, -⟩ := (cycleEpilogueReady_iff s).1 hready
  rw [userEnd_eq_core] at hu
  simp only [Bind.bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, userEndCore_run' s] at hu
  have read : (readReg Register.ShouldAdvanceSS : SailM Bool)
      { s with regs := endCoreFn s.regs } =
      .ok (endCoreFn s.regs).ShouldAdvanceSS { s with regs := endCoreFn s.regs } := rfl
  simp only [read] at hu
  split at hu
  · rename_i hss
    exact Or.inr ⟨(endSS s.regs).symm.trans hss, hu⟩
  · rename_i hss
    refine Or.inl ⟨?_, ?_⟩
    · rw [endSS] at hss
      simpa using hss
    · change EStateM.Result.ok () _ = _ at hu
      injection hu with _ h2
      exact h2.symm

/-- Two runs: equal `choiceState` and `choiceOcc` after `userEnd`. -/
theorem userEnd_choice_agree [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    {s s' u u' : State} (hr : StepInt.CycleEpilogueReady s)
    (hr' : StepInt.CycleEpilogueReady s')
    (hss : s.regs.ShouldAdvanceSS = s'.regs.ShouldAdvanceSS)
    (hreg : Agree ssReads (endCoreFn s.regs) (endCoreFn s'.regs))
    (hcs : s.choiceState = s'.choiceState) (hocc : s.choiceOcc = s'.choiceOcc)
    (hu : StepInt.userEnd s = .ok () u) (hu' : StepInt.userEnd s' = .ok () u') :
    u.choiceState = u'.choiceState ∧ u.choiceOcc = u'.choiceOcc := by
  rcases userEnd_occ s u hr hu with ⟨h1, rfl⟩ | ⟨h1, e⟩ <;>
    rcases userEnd_occ s' u' hr' hu' with ⟨h2, rfl⟩ | ⟨h2, e'⟩
  · exact ⟨hcs, hocc⟩
  · rw [h1, h2] at hss; cases hss
  · rw [h1, h2] at hss; cases hss
  · obtain ⟨-, -, hc, ho⟩ := choiceAgree_of_query_requires query_ssAdvance
      ssAdvance_requires
      (s₁ := { s with regs := endCoreFn s.regs }) (s₂ := { s' with regs := endCoreFn s'.regs })
      hreg hcs hocc e e'
    exact ⟨hc, ho⟩

end IsaWitness.ModelIface.Step.TwoRun
