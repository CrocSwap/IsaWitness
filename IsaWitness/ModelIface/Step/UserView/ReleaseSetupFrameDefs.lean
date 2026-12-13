/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.CycleExecuteFrames
namespace IsaWitness.Std.UserView

/-- A register observation unaffected by the instruction setup writes. The quiet PMU
and SPE clauses come from the cycle's proved bookkeeping footprint. -/
structure SetupStable {α : Sort _} (p : Regs → α) : Prop where
  quiet : ∀ r old, p (bookkeepingReg.set r old) = p old
  flags : ∀ s, p (midFlags s).regs = p s.regs
  record : ∀ s enc w cond, p (recordInstr s enc w cond).regs = p s.regs
  fetch : ∀ s va, p (fetchRegs s va) = p s.regs

end IsaWitness.Std.UserView
end
