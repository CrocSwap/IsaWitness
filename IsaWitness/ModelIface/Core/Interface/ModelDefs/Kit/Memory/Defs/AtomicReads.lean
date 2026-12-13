/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.AtomicReads` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit.AtomicReads
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
    IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.FeatureGate
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- Shared read footprint for EL0 Load/Store, Ordered, RCpc, LSE Atomic, and Exclusive programs. -/
@[expose]
def ldstReads : List Loc :=
  BtiStep.btiReads ++
  (List.finRange 31).map Loc.gpr ++
  [ .field .SP_EL0, .field .FeatureImpl, .field .TSTATE,
    .pstate .EL,
    .bBool .SPESampleInFlight,
    .bBitVec_64 .SCR_EL3, .bBitVec_64 .HCR_EL2,
    .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2,
    .bBitVec_64 .MPAM0_EL1, .bBitVec_64 ._MPAM1_EL1,
    .bBitVec_64 .MPAM2_EL2, .bBitVec_64 ._MPAM3_EL3,
    .bBitVec_64 .MPAMIDR_EL1, .bBitVec_64 .MPAMHCR_EL2,
    .bBitVec_64 .MPAMVPMV_EL2,
    .bBitVec_64 .MPAMVPM0_EL2, .bBitVec_64 .MPAMVPM1_EL2,
    .bBitVec_64 .MPAMVPM2_EL2, .bBitVec_64 .MPAMVPM3_EL2,
    .bBitVec_64 .MPAMVPM4_EL2, .bBitVec_64 .MPAMVPM5_EL2,
    .bBitVec_64 .MPAMVPM6_EL2, .bBitVec_64 .MPAMVPM7_EL2 ]

end IsaWitness.Std.LdstKit.AtomicReads
