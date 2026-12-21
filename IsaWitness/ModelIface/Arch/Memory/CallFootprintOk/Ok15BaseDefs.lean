/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false

/-- Exact 19 non-architectural / async-tag-fault registers
written on OK paths of `Mem_read` / `Mem_read__1`.
Disjoint from `cfgLocs`, `EDSCR`, `DLR_EL0`, `DSPSR_EL0`, `MDCCSR_EL0`, `PSTATE`, GPRs, etc. -/
def memReadOkWrites15 : List Loc :=
  [ .field .RC, .field .SPESampleOpType,
    .bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass,
    .bBitVec_32 .GICC_CTLR, .bBitVec_64 .EDWAR,
    .bBitVec_64 .TFSRE0_EL1, .bBitVec_64 .TFSR_EL1, .bBitVec_64 .TFSR_EL2, .bBitVec_64 .TFSR_EL3,
    .bBool .InGuardedPage, .bBool .SPESampleInstIsNV2, .bBool .SPESampleSubclassValid,
    .bOption_InterruptID .__GIC_Active, .bOption_InterruptID .__GIC_Pending,
    .bVector_BitVec_64_32 .SPESampleAddress,
    .bVector_Bool_32 .SPESampleAddressValid,
    .bVector_Bool_32 .SPESampleCounterPending,
    .bVector_Bool_32 .SPESampleCounterValid ]

/-- Projection onto all register locations disjoint from `memReadOkWrites15`. -/
def memOutside15 :
    State → { l : Loc // ∀ w ∈ memReadOkWrites15, w.overlaps l = false } → Regs :=
  outside memReadOkWrites15


end IsaWitness.Std.Mem.CallFootprintOk
