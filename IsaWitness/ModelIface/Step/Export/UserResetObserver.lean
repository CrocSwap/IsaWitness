/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Reset42.Poll
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.SeeScope
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable [IsaWitness.ModelIface.Step.StepFacts]

open Sail.ConcurrencyInterfaceV1 ArmFull.Functions IsaWitness.Std.Exception.SvcDecode

#prop_gen ArmFull.Functions.undefined_InterruptReq SeeKeep SeeAuto by
  write_keep_inst_tac SeeKeep SeeAuto

private theorem first42 : SeeKeep (undefined_bool_at (.site 7639) ()) := by
  write_keep_inst_tac SeeKeep SeeAuto

private theorem fetch42 : SeeKeep svcFetchRun := by
  unfold svcFetchRun
  write_keep_inst_tac SeeKeep SeeAuto <;>
    first | exact LocAlg.regmap_set_comm _ (by decide) _ _
          | exact (LocAlg.regmap_set_comm _ (by decide) _ _).symm

private theorem move42 {α : Type} {p : SailM α} (h : SeeKeep p) (v : Int) (s : State) :
    p (W Register.SEE v s) = mapFin (W Register.SEE v) (p s) := by
  have keep := (SeeKeep.iff p).1 h
  unfold WKeep at keep
  exact keep v s

/-- The observer stops before decode. Every choice, interrupt check and
fetch result therefore agrees, including the failure and non-A64 cases. -/
theorem cycleA64Word_See (s : State) (v : Int) :
    cycleA64Word (W Register.SEE v s) = cycleA64Word s := by
  unfold cycleA64Word
  rw [move42 first42]
  cases (undefined_bool_at (.site 7639) () : SailM Bool) s with
  | error => rfl
  | ok b t =>
    simp only [mapFin, move42 (SeeAuto.ArmFull.Functions.Halted ())]
    cases Halted () t with
    | error => rfl
    | ok halted u =>
      cases halted with
      | true => rfl
      | false =>
        simp only [mapFin,
          move42 (SeeAuto.ArmFull.Functions.undefined_InterruptReq (.site 7640) ())]
        cases undefined_InterruptReq (.site 7640) () u with
        | error => rfl
        | ok req p =>
          simp only [mapFin, move42 (SeeAuto.ArmFull.Functions.TakePendingInterrupts _)]
          cases TakePendingInterrupts (allPendingClasses req) p with
          | error => rfl
          | ok taken q =>
            cases taken with
            | true => rfl
            | false =>
              simp only [mapFin, move42 fetch42]
              cases svcFetchRun q with
              | error => rfl
              | ok result _ =>
                rcases result with _ | ⟨enc, word⟩
                · rfl
                · cases enc <;> rfl

end IsaWitness.Std.UserView.SeeScope
