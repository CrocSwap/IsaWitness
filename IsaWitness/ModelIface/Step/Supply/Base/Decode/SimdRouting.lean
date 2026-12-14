/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 4096
namespace IsaWitness.Std.Decode.SimdRouting
@[expose] public section
end
@[expose] def topMask : BitVec 32 := 0x0E000000#32

end IsaWitness.Std.Decode.SimdRouting
