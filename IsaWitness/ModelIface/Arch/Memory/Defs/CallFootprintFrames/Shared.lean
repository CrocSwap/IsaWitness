/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
set_option autoImplicit false

namespace IsaWitness.Std.Mem.CallFootprintFrames

omit hMF in
/-- Complete syntactic register write set across the memory / atomic / exclusive call closures (ok +
  error). -/
def memCallWrites : List Loc :=
  allGprLocs ++ allPStateLocs ++ allZLocs ++ allPLocs ++
  [ .field .BTypeNext, .field .Branchtypetaken, .field .FPCR, .field .FPSR, .field
      .PMUEventAccumulator, .field .RC, .field .SPESampleOpType, .field .SP_EL0, .field .SP_EL1,
      .field .SP_EL2, .field .SP_EL3, .field .TSTATE, .field .«_FFR», .field .«_PC», .field .«_ZA»,
      .field .«__BranchTaken»,
    .bBitVec_2 .SPESampleClass,
    .bBitVec_8 .SPESampleSubclass,
    .bBitVec_32 .DFSR_S, .bBitVec_32 .EDESR, .bBitVec_32 .GICC_CTLR, .bBitVec_32 .IFSR_S,
        .bBitVec_32 .LR_mon, .bBitVec_32 .SCR, .bBitVec_32 .SPSR_mon, .bBitVec_32 .SP_mon,
        .bBitVec_32 ._DBGDSCRext, .bBitVec_32 ._DBGDSCRint, .bBitVec_32 ._DFAR_NS, .bBitVec_32
        ._DFAR_S, .bBitVec_32 ._DFSR_NS, .bBitVec_32 ._DLR, .bBitVec_32 ._DSPSR, .bBitVec_32
        ._DSPSR2, .bBitVec_32 ._EDSCR, .bBitVec_32 ._ELR_hyp, .bBitVec_32 ._HDFAR, .bBitVec_32
        ._HIFAR, .bBitVec_32 ._HPFAR, .bBitVec_32 ._HSR, .bBitVec_32 ._IFAR_NS, .bBitVec_32
        ._IFAR_S, .bBitVec_32 ._IFSR_NS, .bBitVec_32 ._SPSR_hyp, .bBitVec_32 ._SPSR_svc,
    .bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .DLR_EL0, .bBitVec_64 .DSPSR_EL0, .bBitVec_64 .EDWAR,
        .bBitVec_64 .ELR_EL1, .bBitVec_64 .ELR_EL2, .bBitVec_64 .ELR_EL3, .bBitVec_64 .ESR_EL1,
        .bBitVec_64 .ESR_EL2, .bBitVec_64 .ESR_EL3, .bBitVec_64 .FAR_EL1, .bBitVec_64 .FAR_EL2,
        .bBitVec_64 .FAR_EL3, .bBitVec_64 .GCSPR_EL0, .bBitVec_64 .GCSPR_EL1, .bBitVec_64
        .GCSPR_EL2, .bBitVec_64 .GCSPR_EL3, .bBitVec_64 .HPFAR_EL2, .bBitVec_64 .ICC_PMR_EL1,
        .bBitVec_64 .IFSR32_EL2, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .MDSCR_EL1, .bBitVec_64
        .MFAR_EL3, .bBitVec_64 .PFAR_EL1, .bBitVec_64 .PFAR_EL2, .bBitVec_64 .PMICNTR_EL0,
        .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .SPESampleEvents,
        .bBitVec_64 .SPESamplePreviousBranchAddress, .bBitVec_64 .SPSR_EL1, .bBitVec_64 .SPSR_EL2,
        .bBitVec_64 .SPSR_EL3, .bBitVec_64 .SPSR_abt, .bBitVec_64 .SPSR_fiq, .bBitVec_64 .SPSR_irq,
        .bBitVec_64 .SPSR_und, .bBitVec_64 .TFSRE0_EL1, .bBitVec_64 .TFSR_EL1, .bBitVec_64
        .TFSR_EL2, .bBitVec_64 .TFSR_EL3,
    .bBool .InGuardedPage, .bBool .SPESampleInstIsNV2, .bBool .SPESamplePreviousBranchAddressValid,
        .bBool .SPESampleSubclassValid, .bBool .__ExclusiveMonitorSet, .bBool .__last_branch_valid,
    .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__last_cycle_count, .bInt
        .__num_ctx_breakpoints,
    .bOption_InterruptID .__GIC_Active, .bOption_InterruptID .__GIC_Pending,
    .bVector_BitVec_64_32 .SPESampleAddress,
    .bVector_BitVec_64_64 .Records_INF, .bVector_BitVec_64_64 .Records_SRC, .bVector_BitVec_64_64
        .Records_TGT,
    .bVector_Bool_32 .SPESampleAddressValid, .bVector_Bool_32 .SPESampleCounterPending,
        .bVector_Bool_32 .SPESampleCounterValid ]

omit hMF in
/-- Projection outside `memCallWrites`. -/
def memOutside : State → { l : Loc // ∀ w ∈ memCallWrites, w.overlaps l = false } → Regs :=
  outside memCallWrites

end IsaWitness.Std.Mem.CallFootprintFrames
