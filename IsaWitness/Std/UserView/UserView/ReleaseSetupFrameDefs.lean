/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEncoding
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.Arch.Fetch.FetchStmt

public section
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
