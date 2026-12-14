/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Source boundaries around the conditional BTI-cycle calls. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- The source preamble up to and including the EDESR read. -/
theorem userPrefixCore_before_debug :
    (userPrefixCore : SailM (__InstrEnc × BitVec 32)) = (do
      let drawn ← userPrefixA
      let _ ← readReg Register.EDESR
      pure drawn) := by
  simp only [userPrefixCore, userPrefixA, bind_assoc, pure_bind]

private theorem readAdvanceTwice {α : Type} (next : Bool → SailM α) :
    (do
      let _ ← readReg Register.ShouldAdvanceSS
      let advance ← readReg Register.ShouldAdvanceSS
      next advance) =
    (do
      let advance ← readReg Register.ShouldAdvanceSS
      next advance) := by
  funext s
  rfl

/-- The original epilogue tail factors at its decision to run SSAdvance. -/
theorem userEndTail_before_ssAdvance :
    (userEndTail : SailM Unit) = (do
      userEndCore
      let advance ← readReg Register.ShouldAdvanceSS
      if advance then SSAdvance () else pure ()) := by
  simp only [userEndTail, userEndCore, bind_assoc, pure_bind, ite_bind', readAdvanceTwice]

/-- With no pending EDESR event, the original prefix returns the copied core's exact result. -/
theorem userPrefix_eq_core (s : State) (hz : EdesrZero s.regs) :
    userPrefix s = userPrefixCore s := by
  rw [userPrefix_split, userPrefixCore_before_debug]
  have hframe := userPrefixA_edesr s
  rcases hp : userPrefixA s with ⟨drawn, afterPrefix⟩ | ⟨error, failed⟩
  · simp only [hp, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf, edesrP] at hframe
    have hstatus : afterPrefix.regs.bank_BitVec_32 Bank_BitVec_32.EDESR = 0#32 :=
      hframe.trans hz
    simp [bind, EStateM.bind, hp, PreSail.readReg_apply, readReg, hstatus, IsZero, pure,
          EStateM.pure]
  · simp [bind, EStateM.bind, hp]

/-- The original epilogue runs the core between SPEPostExecution and the single-step decision. -/
theorem userEnd_eq_core :
    (userEnd : SailM Unit) = (do
      SPEPostExecution ()
      userEndCore
      let advance ← readReg Register.ShouldAdvanceSS
      if advance then SSAdvance () else pure ()) := by
  simp only [userEnd_split, userEndTail_before_ssAdvance]

end IsaWitness.Std.UserView
