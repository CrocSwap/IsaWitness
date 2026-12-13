/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Register footprint of a general-purpose memory access (statement only)

The step schema ends a form's memory access at a `Call`; which registers that call may change is a
separate fact,
stated here and NOT yet proved.

The closures of `Mem_read` and `Mem_set` contain functions that write registers. Most are on the
fault and
exception-entry path, which ends in a thrown exception, but some can run on a successful access:
* PMU event counting (`PMUEvent`),
* statistical profiling (`SPESampleLoadStore`, `SPESetData*Address`, `SPEStart/StopCounter`),
* the model's interrupt-controller MMIO page (`__WriteGIC`, `__GIC_*`),
* transactional memory (`FailTransaction`, `RestoreTransactionCheckpoint*`),
* watchpoints and halting debug (`AArch64_CheckWatchpoint`, `Halt`),
* the branch record buffer.

So the frame is stated under a quietness condition `Quiet`, which rules those out. It is a parameter
here. Its
intended content: these features are off or idle in the pre-state (Sail predicates on the
registers), and the access
does not reach the interrupt-controller or UART page. The last condition depends on translation, so
it cannot be
stated on the registers alone.
-/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

omit hMF in
/-- Every successful EL0 general-purpose read of `n` bytes at `va`, from a quiet state, leaves every
register
unchanged. -/
def MemReadKeepsRegs (Quiet : State → BitVec 64 → AccessDescriptor → Prop) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (s s' : State) (v : BitVec (n * 8)),
    s.regs.PSTATE.EL = EL0 → acc.acctype = AccessType.AccessType_GPR → Quiet s va acc →
    (Mem_read va n acc : SailM _) s = .ok v s' → s'.regs = s.regs

omit hMF in
/-- Every successful EL0 general-purpose write of `n` bytes at `va`, from a quiet state, leaves
every register
unchanged. -/
def MemSetKeepsRegs (Quiet : State → BitVec 64 → AccessDescriptor → Prop) : Prop :=
  ∀ (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (v : BitVec (n * 8)) (s s' : State),
    s.regs.PSTATE.EL = EL0 → acc.acctype = AccessType.AccessType_GPR → Quiet s va acc →
    (Mem_set va n acc v : SailM Unit) s = .ok () s' → s'.regs = s.regs

end IsaWitness.Std.Mem
