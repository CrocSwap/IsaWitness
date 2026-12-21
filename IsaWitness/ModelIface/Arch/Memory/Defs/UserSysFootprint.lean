/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.CallFootprintFrames

namespace IsaWitness.Std.Mem.HintFootprint

/-- `memCallWrites` plus the hint-only state: the event register, the WFE/WFI sleep flags, and the
deferred-SError
syndrome registers ESB updates (`DISR_EL1`, `VDISR_EL2`, `HCR_EL2.VSE`, their AArch32 views, and the
dormant control register). None of them is a user location. -/
def hintWrites : List Loc :=
  memCallWrites ++ [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
    .bBitVec_64 .DISR_EL1, .bBitVec_64 .VDISR_EL2, .bBitVec_64 .HCR_EL2,
    .bBitVec_32 ._DISR, .bBitVec_32 ._VDISR, .bBitVec_32 ._HCR, .bBitVec_32 ._DormantCtlReg]

def hintOutside : State → { l : Loc // ∀ w ∈ hintWrites, w.overlaps l = false } → Regs :=
  outside hintWrites

end IsaWitness.Std.Mem.HintFootprint

open IsaWitness.Std.Mem.HintFootprint

namespace IsaWitness.Std.Mem.UserSysFootprint

/-- `hintWrites` plus the EL0 system-operation writes (access-check traps, PAR / fault syndromes,
  SME state). -/
def userSysWrites : List Loc :=
  hintWrites ++ [.bBitVec_128 ._PAR_EL1,
    .bBitVec_64 .PAR_S,
    .bBitVec_64 .HDFGRTR_EL2,
    .bBitVec_64 .VTCR_EL2,
    .bVector_BitVec_64_16 .ICH_LR_EL2,
    .field .«_ZT0»,
    .bBitVec_64 .BRBINFINJ_EL1,
    .bBitVec_64 .PAR_NS,
    .bBitVec_64 .BRBSRCINJ_EL1,
    .bBitVec_64 .BRBTGTINJ_EL1]

def userSysOutside : State → { l : Loc // ∀ w ∈ userSysWrites, w.overlaps l = false } → Regs :=
  outside userSysWrites

end IsaWitness.Std.Mem.UserSysFootprint
