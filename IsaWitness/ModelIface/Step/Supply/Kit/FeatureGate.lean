/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.FeatureGate
theorem feature_agree (f : Feature) {r r' : Regs} {reads : List Loc} (h : Agree reads r r')
    (member : Loc.field .FeatureImpl ∈ reads) : featureAt r f = featureAt r' f := by
  have he := congrArg (fun r : Regs => r.FeatureImpl) (h _ member)
  exact featureAt_congr he f

-- CORE: a successful BTI check returns the original state; the failure path never reaches the body.
end IsaWitness.Std.FeatureGate
