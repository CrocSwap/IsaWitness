/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Supply.Base.Decode.SimdRouting
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Decode.SimdRouting
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Decode.LdstRouting
/-- Bits 27 and 25 of the word. -/
@[expose] def topMask : BitVec 32 := 0x0A000000#32
/-- LOAD/STORE: bit 27 set, bit 25 clear. -/
@[expose] def topValue : BitVec 32 := 0x08000000#32

end IsaWitness.Std.Decode.LdstRouting
