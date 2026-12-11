/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Features

@[expose] public section

/-!
# Cycle readiness atoms (v2.5)

Model-artifact premises of the per-cycle factoring (burn-4):

* `EmulatorTerminationOff`: the model's emulator hook `__emulator_termination_opcode` is `none`, so no instruction
  is treated as an emulator stop. It is a model artifact with no architectural counterpart; the witness state sets it.
* `EdesrZero`: EDESR (External Debug Event Status) is zero, so no pending halting debug event fires at the cycle
  boundary. It is debug configuration, discharged by the L5 debug-quiet facts / the GB10 witness.

Kept out of `CensusReady`, so existing readiness proofs are unchanged; the cycle theorems take `CycleReady`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std

/-- (v2.5) The emulator termination hook is off. -/
def EmulatorTerminationOff (r : Regs) : Prop := r.__emulator_termination_opcode = none

/-- (v2.5) No external debug event is pending. -/
def EdesrZero (r : Regs) : Prop := Register.EDESR.get r = 0#32

/-- (v2.5) The cycle readiness atoms, together. -/
structure CycleReady (r : Regs) : Prop where
  emulatorOff : EmulatorTerminationOff r
  edesrZero : EdesrZero r

instance (r : Regs) : Decidable (EmulatorTerminationOff r) := by unfold EmulatorTerminationOff; infer_instance
instance (r : Regs) : Decidable (EdesrZero r) := by unfold EdesrZero; infer_instance

end IsaWitness.Std
