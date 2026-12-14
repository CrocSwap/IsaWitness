/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
open IsaWitness.Std.BtiStep
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.BtiEffects
variable {F : Type}
theorem bumps_noRaise (ks : List Nat) {p : Prog} (h : p.NoRaise) : (bumps ks p).NoRaise := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact .bump ih

end IsaWitness.ModelIface.Step.Supply.Kit.BtiEffects

namespace IsaWitness.Std.BtiStep
export IsaWitness.ModelIface.Step.Supply.Kit.BtiEffects (bumps_noRaise)
end IsaWitness.Std.BtiStep
