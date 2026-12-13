/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.ReadyBtiStep.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.ReadyBtiStep
variable {F : Type}
def ExecEq (body : F → SailM Unit) (E : ExecSpec F) : Prop :=
  ∀ x (s : State), ExecutionConfig s.regs → body x s = (E.prog x).run s
end IsaWitness.Std.ReadyBtiStep
