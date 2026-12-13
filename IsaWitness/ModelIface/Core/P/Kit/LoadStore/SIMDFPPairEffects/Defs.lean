/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairEffects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPEffects
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPPairLoad
public import IsaWitness.ModelIface.Core.P.Kit.BtiEffects

@[expose] public noncomputable section

/-! Static call, choice and register-write bounds of the SIMD/FP pair programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit




end IsaWitness.Std.LdstKit
