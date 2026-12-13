/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDFPReads.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPLoad
public import IsaWitness.ModelIface.Core.P.Kit.VectorResult

@[expose] public noncomputable section

/-! Register reads of the EL0 SIMD/FP access, SP check, writeback, and statistical sampling. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

end IsaWitness.Std.LdstKit
