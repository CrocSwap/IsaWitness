/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangedBtiStep

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.FeatureGate

def guard (f : Feature) (yes no : SailM Unit) : SailM Unit :=
  fun s => if featureAt s.regs f then yes s else no s

end IsaWitness.Std.FeatureGate
