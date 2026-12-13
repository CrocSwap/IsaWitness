/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.SIMDFPReads.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open IsaWitness.Std.SimdAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
@[expose]
def descriptorBanks : List Bank_BitVec_64 :=
  [.MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3, .MPAMSM_EL1, .MPAMIDR_EL1, .MPAMHCR_EL2,
   .MPAMVPMV_EL2, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2, .MPAMVPM3_EL2,
   .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2]

@[expose]
def vectorMemoryReads : List Loc :=
  [.pstate .EL, .field .TSTATE, .field .SP_EL0, .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
   .bBool .SPESampleInFlight, .bBitVec_8 .SPESampleSubclass] ++ descriptorBanks.map Loc.bBitVec_64
       ++
    VectorResult.reads ++ Forms.AddSubShift.readsList
end IsaWitness.Std.LdstKit
