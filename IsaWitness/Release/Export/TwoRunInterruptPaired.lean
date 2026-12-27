/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
public import IsaWitness.Release.Export.TwoRunInterruptDescriptor
public import IsaWitness.Release.Export.TwoRunCallNodes

/-! The scalar memory calls of a replay under two descriptors. The reference call succeeded. The
actual call returns the same value and keeps the relation between the runs, or takes a data abort
from the actual state before the call. What the two states must supply is stated per call. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunPairRetry
open IsaWitness.Release.Export.TwoRunCallNodes
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.Mem.Store (PairPost)
open IsaWitness.Std.UserView (CycleExecReady)
set_option autoImplicit false


variable [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

/-! Pair calls that cross a 16-byte quantity at an address aligned to half the pair. -/

/-! A data abort of a memory call leaves EL0. One state only: nothing relates it to another
run, so it applies to a reference run as well. -/

omit [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts] in
theorem abortedLate {s t : State} {c : Cfg} {acc : AccessDescriptor} {al : Bool}
    {va : BitVec 64} (h : AbortUserProjectionReady s c acc al va t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨⟨el, _, hel, _, _, eq, _⟩, _⟩ := h
  rw [eq]
  rcases hel with h | h <;> rw [h] <;> decide

section Late
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}

end Late

end IsaWitness.Release.Export.Interrupt
end
