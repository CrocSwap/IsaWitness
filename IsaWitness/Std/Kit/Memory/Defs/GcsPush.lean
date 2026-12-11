/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
public import IsaWitness.Std.Base.Schema

@[expose] public section

/-! The GCS push keeps the branch's execution configuration on successful returns. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Memory

def callConfig (s : State) :=
  (s.regs.PSTATE.EL, s.regs.PSTATE.nRW, s.regs.FeatureImpl,
    Register.__max_implemented_sveveclen.get s.regs, Register.__max_implemented_smeveclen.get s.regs)

end IsaWitness.Std.Memory
