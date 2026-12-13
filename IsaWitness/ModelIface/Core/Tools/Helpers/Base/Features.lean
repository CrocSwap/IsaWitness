/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.Features
import IsaWitness.Base.Interface.Features
public import ArmFull
public import Sail.ConcurrencyInterfaceV1

public noncomputable section

/-! Feature lookup. `featureAt r f` is the frozen model's Boolean answer for feature `f`: the
`FeatureImpl` slot that
`IsFeatureImplemented` reads, addressed by the typed `Feature` enum. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false

/-- The lookup reads only `FeatureImpl`. -/
theorem featureAt_congr {r r' : Regs} (h : r.FeatureImpl = r'.FeatureImpl) (f : Feature) :
    featureAt r f = featureAt r' f := by
  unfold featureAt; rw [h]

end IsaWitness.Std
