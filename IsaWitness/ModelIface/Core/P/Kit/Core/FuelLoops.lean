/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
-- CORE: Symbolic fuel induction identifies the actual generic Sail repeat-until
-- combinator with the state/error-preserving runtime loop; no machine profile,
-- successful step, concrete fuel unroll or termination beyond exhaustion is assumed.
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.Kit.Core.FuelLoops

theorem until_eq {ρ α : Type} (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α) :
    (sailUntilFuelM fuel condition initial body : SailME ρ α) =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM α) : SailME ρ α)
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration body condition) initial := by
  induction fuel generalizing initial with
  | zero => rfl
  | succ fuel ih =>
    funext state
    rw [sailUntilFuelM, IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop_succ,
        IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration_eq]
    simp only [Bind.bind, Pure.pure, ExceptT.mk, ExceptT.run, ExceptT.bindCont, ExceptT.bind,
        ExceptT.pure, EStateM.bind, EStateM.pure]
    cases bodyResult : body initial state with
    | error error current =>
        simp [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, bodyResult]
    | ok result current =>
      cases result with
      | error returned => simp [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, bodyResult]
      | ok value =>
        simp only [bodyResult]
        cases stopResult : condition value current with
        | error error final =>
            simp [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, stopResult]
        | ok result final =>
          cases result with
          | error returned =>
              simp [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, stopResult]
          | ok finished =>
            cases finished with
            | false => simpa [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, stopResult]
                         using congrFun (ih value) final
            | true => simp [Pure.pure, EStateM.bind, ExceptT.bindCont, EStateM.pure, stopResult]

theorem until_eq_apply {ρ α : Type} (fuel : Nat)
    (condition : α → SailME ρ Bool) (initial : α) (body : α → SailME ρ α)
    (state : SequentialState Regs oracleChoiceSource) :
    (sailUntilFuelM fuel condition initial body : SailME ρ α) state =
      IsaWitness.Std.Kit.StepRuntime.nativeFuelLoop fuel
        (monadLift (loopFuelExhausted () : SailM α) : SailME ρ α)
        (IsaWitness.Std.Kit.StepRuntime.exceptUntilIteration body condition) initial state :=
  congrFun (until_eq fuel condition initial body) state

end IsaWitness.Std.Kit.Core.FuelLoops
