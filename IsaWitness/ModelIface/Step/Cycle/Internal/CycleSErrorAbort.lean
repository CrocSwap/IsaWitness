/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException


public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- The actual abort hook logs its fault. Exception entry cannot run the normal
tail, and its architectural error in AArch64 is ExceptionTaken. -/
theorem abortEntryTail_noSError {α : Type} (fault : FaultRecord) (target : BitVec 2)
    (record : ExceptionRecord) (ret : BitVec 64) (offset : Int) (tail : Unit → SailM α)
    (s : State) (nonReset : BttNotReset s.regs) (a64 : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt ((take_exception (some fault) >>= fun _ =>
      AArch64_TakeException target record ret offset) >>= tail) s := by
  let recorded : State := {s with events := s.events.push (.takeException (some fault))}
  have log : take_exception (some fault) s = .ok () recorded := rfl
  rw [bind_assoc]
  refine avoidsSErrorBindAt (avoidsSErrorOfOk log) fun value after ran => ?_
  rw [log] at ran
  cases ran
  refine avoidsSErrorBindAt ?_ fun value final returned => ?_
  · intro b t error
    have classified := (Decode.takeException_user_eq target record ret offset recorded
      (.Error_SError b) t nonReset a64 error).1
    cases classified
  · exact False.elim (Decode.takeException_noOk target record ret offset recorded value final
      returned)

end IsaWitness.Std.UserView
end
