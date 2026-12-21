/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3DataAbort
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.EntryEvents
public import IsaWitness.ModelIface.Step.Interface.SveV1.V.Trap
public import IsaWitness.Cycle.Interface.Kit

public section
namespace IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open Exception Exception.Iesb Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 12000

/-- Exception entry follows a failed translation without a data read.
The Z bank at the exception hook is still the caller's bank. The receipt
keeps exception-entry writes distinct from the attempted load. -/
theorem byteAbortEntry [IsaWitness.ModelIface.Step.StepFacts]
    {x s before : State} (h : ExecW x s)
    {va : BitVec 64} {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_SVE)
    (rb : before.regs = s.regs) {fault : FaultRecord}
    (shape : TranslationFaultShape fault) (access : fault.access = acc) :
    ∃ t, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.events = before.events.push (.takeException (some fault)) ∧ t.mem = before.mem ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false := by
  have ready := h.2.1
  have not16 : s.regs.«__ThisInstrEnc» ≠ .__T16 := by rw [ready.2]; intro e; cases e
  obtain ⟨el, rec, entry, t, lvl, ty, same, hm, _, ev, ctx, quiet, take, run, target,
      receipt, _, _, idle, _⟩ :=
    IsaWitness.ModelIface.Step.S3DataAbort.dataAbort_take_log s before va fault h.1
      ready.1.1 ready.1.2.1 ready.1.2.2 not16 rb shape (by rw [access, kind]; rfl)
  have log := takeException_events el rec _ _ entry t ctx quiet _ take
  have mem := receipt
  obtain ⟨_, _, _, _, _, _, _, _, _, mt, _⟩ := mem
  let hook := { entry with events := before.events }
  have record : take_exception (some fault) hook = .ok () entry := by
    have heq : { entry with events := before.events.push (.takeException (some fault)) } =
        entry := by rw [← ev]
    exact congrArg (fun u => EStateM.Result.ok () u) heq
  rw [rb] at take receipt
  exact ⟨t, run, log.trans ev, mt.trans hm,
    ⟨fault, before, hook, entry, rec, el, rb, shape, access, run, same, record,
      ty, lvl, take, target, receipt⟩, idle⟩

end IsaWitness.Std.SveV1
