/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorEntry
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff


public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt

/-- An actual A64 entry cannot report SError, even when it takes a model-error outcome. -/
theorem noSError_of_a64ExceptionEntry (target : BitVec 2) (record : ExceptionRecord)
    (ret : BitVec 64) (offset : Int) (s : State) (nonReset : BttNotReset s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt (AArch64_TakeException target record ret offset) s := by
  intro b t error
  have impossible := (Decode.takeException_user_eq target record ret offset s
    (.Error_SError b) t nonReset a64 error).1
  cases impossible

/-- Carry the mode and branch type through a source-proved exception handoff. -/
theorem noSError_of_a64ExceptionHandoff {action : SailM Unit} {s : State}
    (handoff : Lead action s (fun next => ∃ target record ret offset,
      next = AArch64_TakeException target record ret offset))
    (nonReset : BttNotReset s.regs) (a64 : s.regs.PSTATE.nRW = 0#1) :
    AvoidsSErrorAt action s := by
  obtain ⟨next, before, ⟨target, record, ret, offset, rfl⟩, frame, equation⟩ := handoff
  intro b t error
  rw [equation] at error
  exact noSError_of_a64ExceptionEntry target record ret offset before
    (by rw [frame.1]; exact nonReset) (by rw [frame.1]; exact a64) b t error

/-- The actual undefined-instruction entry uses the classified A64 entry path. -/
theorem a64Undef_noSError (s : State) (user : Debug.UserCtx s) (nonReset : BttNotReset s.regs) :
    AvoidsSErrorAt (AArch64_UndefinedFault ()) s := by
  have route := undefEntry s (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    user.el0 (rq_el2Enabled s user.noAArch32Above.2.2) rfl
  obtain ⟨next, before, ⟨record, _, _, exactCall⟩, frame, equation⟩ := route
  refine noSError_of_a64ExceptionHandoff ?_ nonReset user.aarch64
  exact ⟨next, before, ⟨_, record, _, _, exactCall⟩, frame, equation⟩

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_selected_decode {real : Type} [SailReal real] {P I Selected : State →
  Prop}
    (ready : LatchedCycleInv P I CycleEpilogueReady Selected)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
        :
    NoSErrorStep (real := real) P := by
  apply cycleTry_noSError_of_latched_cuts (real := real) ready pending
  apply userBody_noSError_of_selected_decode (real := real) ready fetch decode
  · intro enc word ex s phase incoming
    have live := ready.stepReady phase
    exact a64ExecHandler_noSError_of_undef enc word ex s live.user
      (a64Undef_noSError s live.user live.btt) incoming
  · exact fun _ h => h

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_latched_decode {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
        :
    NoSErrorStep (real := real) P :=
  cycleTry_noSError_of_selected_decode ready.atLatch pending fetch (fun t live _ => decode t live)

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_phase_cuts {real : Type} [SailReal real] {P I : State → Prop}
    (ready : CycleInv P I CycleEpilogueReady)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ w t, I t → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 w) t) :
    NoSErrorStep (real := real) P :=
  cycleTry_noSError_of_latched_decode ready pending fetch (fun t phase _ => decode _ t phase)

end IsaWitness.Std.UserView
end
