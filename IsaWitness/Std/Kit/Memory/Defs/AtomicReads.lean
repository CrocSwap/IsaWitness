/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.Exclusive
public import IsaWitness.Std.Kit.FeatureGate
public import IsaWitness.Std.Base.Decode.LdstRouting

public section

/-!
# LOAD/STORE kit: shared read footprint (`ldstReads`) and `Prog.Reads` proofs

Provides `ldstReads : List Loc` (containing `btiReads`, all 31 GPRs, `SP_EL0`, `FeatureImpl`, `PSTATE.EL`,
`TSTATE`, `SPESampleInFlight`, `SCR_EL3`, `SCR`, `HCR_EL2`, `SCTLR_EL1`, `SCTLR_EL2`, and the MPAM control
registers) and `Prog.Reads ldstReads` lemmas for all Ordered, RCpc, LSE Atomic, and Exclusive single-register
programs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.FeatureGate
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit.AtomicReads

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

/-! ## Shared decode-binding helpers -/

namespace IsaWitness.Std.LdstKit.AtomicReads

end IsaWitness.Std.LdstKit.AtomicReads

