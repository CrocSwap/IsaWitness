/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.FeatureGate

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.FeatureProgram

noncomputable def body {F : Type} (f : Feature) (model : F → SailM Unit) (x : F) : SailM Unit :=
  FeatureGate.guard f (model x) (sailThrow (.Error_Undefined ()))

end IsaWitness.Std.FeatureProgram
