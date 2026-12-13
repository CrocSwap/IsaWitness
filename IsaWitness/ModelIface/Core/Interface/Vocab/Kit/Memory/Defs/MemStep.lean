/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.Memory.Defs.MemStep` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.Regime
set_option autoImplicit false

namespace IsaWitness.Std.MemStep
variable {F : Type}
/-- The model's execute equals the program on states with the memory readiness facts. -/
def ExecEqM (body : F → SailM Unit) (E : ExecSpec F) : Prop :=
  ∀ x (s : State), MemReady s → body x s = (E.prog x).run s
end IsaWitness.Std.MemStep
