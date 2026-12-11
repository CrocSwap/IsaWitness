/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.Kit.Exception.Never
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePending

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

source_no_return virtualFIQNever : AArch64_TakeVirtualFIQException ()
source_no_return virtualIRQNever : AArch64_TakeVirtualIRQException ()
source_no_return virtualSErrorNever : AArch64_TakeVirtualSErrorException ()
source_no_return physicalFIQNever : AArch64_TakePhysicalFIQException ()
source_no_return physicalSErrorNever : fun implicitEsb => AArch64_TakePhysicalSErrorException implicitEsb
source_no_return failTransactionNever : fun cause retry interrupt reason =>
  FailTransaction__1 cause retry interrupt reason

private theorem stripDraw {s t : State} {next : Bool → SailM Bool} (site : Nat)
    (a64 : s.regs.PSTATE.nRW = 0#1) (actual :
      ((do let label ← PreSail.occLabel site; (undefined_bool_at label () : SailM Bool)) >>= next) s =
        .ok true t) :
    ∃ value stop, stop.regs.PSTATE.nRW = 0#1 ∧ next value stop = .ok true t := by
  obtain ⟨value, stop, drawn, rest⟩ := UserView.bind_ok actual
  have same := draw_frame site s drawn
  exact ⟨value, stop, by rw [same.1]; exact a64, rest⟩

private theorem takenPollTail {iesb : Bool} {s t : State}
    {SE FIQ IRQ vSE vFIQ vIRQ : Bool}
    (pending : (((((SE || FIQ) || IRQ) || vSE) || vFIQ) || vIRQ) = true)
    (actual : (if vFIQ = true then do
        AArch64_TakeVirtualFIQException ()
        pure true
      else
        (if vIRQ = true then AArch64_TakeVirtualIRQException ()
        else if vSE = true then AArch64_TakeVirtualSErrorException ()
        else if FIQ = true then AArch64_TakePhysicalFIQException ()
        else if IRQ = true then AArch64_TakePhysicalIRQException ()
        else if SE = true then AArch64_TakePhysicalSErrorException iesb
        else pure ()) >>= fun _ => pure true) s = .ok true t) : False := by
  cases vFIQ <;> cases vIRQ <;> cases vSE <;>
    cases FIQ <;> cases IRQ <;> cases SE <;>
    simp only [Bool.false_eq_true, ite_true, ite_false, Bool.or_false, Bool.false_or] at actual pending
  all_goals try contradiction
  all_goals
    obtain ⟨value, selected, asserted, _⟩ := UserView.bind_ok actual
    first
      | exact virtualFIQNever _ value selected asserted
      | exact virtualIRQNever _ value selected asserted
      | exact virtualSErrorNever _ value selected asserted
      | exact physicalFIQNever _ value selected asserted
      | exact Never.physicalIRQ () _ value selected asserted
      | exact physicalSErrorNever _ _ value selected asserted

/-- A real AArch64 poll that returns normally always returns false. -/
theorem takePending_not_true {s t : State} {req : InterruptReq}
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    TakePendingInterrupts req s ≠ .ok true t := by
  intro actual
  unfold TakePendingInterrupts at actual
  repeat' (first | obtain ⟨_, _, a64, actual⟩ := stripDraw _ a64 actual)
  rcases usingAArch32_nrw0 _ a64 with mode | ⟨_, failure⟩
  · rw [IsaWitness.Std.Regime.bind_okS mode] at actual
    simp only [Bool.false_eq_true, ite_false] at actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨virt, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
    obtain ⟨phys, _, _, actual⟩ := UserView.bind_ok actual
    generalize (if (!req.take_SE) = true then false else phys.fst) = SE at actual
    generalize (if (!req.take_FIQ) = true then false else phys.2.snd) = FIQ at actual
    generalize (if (!req.take_IRQ) = true then false else phys.2.fst) = IRQ at actual
    generalize (if (!req.take_vSE) = true then false else virt.fst) = vSE at actual
    generalize (if (!req.take_vFIQ) = true then false else virt.2.snd) = vFIQ at actual
    generalize (if (!req.take_vIRQ) = true then false else virt.2.fst) = vIRQ at actual
    rw [ite_bind_eq] at actual
    split at actual
    · rename_i pending
      simp only [bind_assoc] at actual
      obtain ⟨active, _, _, actual⟩ := UserView.bind_ok actual
      rw [ite_bind_eq] at actual
      cases active
      · simp only [Bool.false_eq_true, ite_false, pure_bind] at actual
        exact takenPollTail pending actual
      · simp only [ite_true] at actual
        obtain ⟨_, _, _, actual⟩ := UserView.bind_ok actual
        rw [ite_bind_eq] at actual
        split at actual
        · simp only [bind_assoc] at actual
          repeat' (first | obtain ⟨_, _, selected, actual⟩ := UserView.bind_ok actual)
          exact failTransactionNever _ _ _ _ _ _ _ (by assumption)
        · simp only [pure_bind] at actual
          exact takenPollTail pending actual
    · rw [pure_bind] at actual
      split at actual <;>
        obtain ⟨_, _, _, returned⟩ := UserView.bind_ok actual <;>
        simp [pure, EStateM.pure] at returned
  · simp only [bind, EStateM.bind, failure] at actual
    cases actual

end IsaWitness.Std.UserView
end
