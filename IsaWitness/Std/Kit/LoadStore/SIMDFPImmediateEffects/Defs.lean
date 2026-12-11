/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairEffects

@[expose] public section

/-! Footprints for signed-immediate vector transfers and optional base writeback. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

abbrev ImmediateEffects (mode : VectorImmediateMode) (load : Bool) (p : Prog) : Prop :=
  ProgramEffects (pairWrites mode.addressing load) (vectorCalls load) (vectorChoices load) p

end IsaWitness.Std.LdstKit
