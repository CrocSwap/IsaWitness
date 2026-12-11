/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.Kit.Exception.Never
public import IsaWitness.Std.Arch.Exception.Internal.Head5
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

theorem exitNeverReturns {α : Type} :
    IsaWitness.Std.Kit.Core.SuccessFrame.NeverReturns
      (throw (Sail.Error.Exit : Sail.Error exception) : SailM α) := by
  intro _ _ _ actual
  cases actual

set_option isawitness.sourceFrame.noReturnFacts
  "IsaWitness.Std.UserView.exitNeverReturns" in
source_no_return topSError32 : fun implicitEsb => AArch32_TakePhysicalSErrorException implicitEsb
source_no_return topSError64 : fun implicitEsb => AArch64_TakePhysicalSErrorException implicitEsb

private theorem topHandler_ok_is_entry {e : exception} {s t : State}
    (actual : topHandler e s = .ok () t) :
    e = .Error_ExceptionTaken () ∧ t = s := by
  cases e with
  | Error_SError implicitEsb =>
    unfold topHandler at actual
    obtain ⟨inA32, state, _, taken⟩ := IsaWitness.Std.Exception.bind_ok actual
    cases inA32
    · simp only [Bool.false_eq_true, ite_false] at taken
      exact False.elim (topSError64 implicitEsb state () t taken)
    · simp only [ite_true] at taken
      exact False.elim (topSError32 implicitEsb state () t taken)
  | Error_ExceptionTaken token =>
    cases token
    exact ⟨rfl, (EStateM.Result.ok.inj actual).2.symm⟩
  | _ => cases actual

/-- In the original cycle catch, success is either an ordinary return or the
exact state carried by ExceptionTaken. SError entry itself cannot return. -/
theorem topCatch_ok_result {action : SailM Unit} {s t : State}
    (actual : sailTryCatch action topHandler s = .ok () t) :
    action s = .ok () t ∨ action s = .error (.User (.Error_ExceptionTaken ())) t := by
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch] at actual
  generalize action s = observed at actual ⊢
  cases observed with
  | ok v finish =>
    exact Or.inl actual
  | error err stopped =>
    cases err with
    | User value =>
      obtain ⟨rfl, rfl⟩ := topHandler_ok_is_entry actual
      exact Or.inr rfl
    | _ => cases actual

end IsaWitness.Std.UserView
end
