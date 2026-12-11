/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.Std.Arch.Exception.Internal.EntryFps
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Std.Arch.Exception.Internal.RdFrames
public import IsaWitness.Std.Arch.Exception.Internal.PostValuesEarly
public import IsaWitness.Std.Arch.Exception.Internal.BranchAddrCongr
public import IsaWitness.Std.Arch.Exception.Internal.PcFrames
public import IsaWitness.Std.Arch.Exception.Internal.ReadsExist
public import IsaWitness.Std.Arch.Exception.Internal.EsrTrace
public import IsaWitness.Std.Arch.Exception.Internal.EcCongr
import IsaWitness.Std.Model.Agree
import IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Arch.Exception.Internal.SpsrValues

/-! Definitions of `IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
public section
/-- Registers that none of `EntryQ.Reads`' queries read. `fetchEntryFp` is a prefix. -/
def entryInertLocs : List Loc :=
  [.bBool .InGuardedPage, .bBool .«__InstructionStep», .field .BTypeCompatible,
   .field .ShouldAdvanceIT, .field .ShouldAdvanceSS]


/-- The registers the entry's queries read, as a footprint: PSTATE in full (`nzcv` and every `PField`), the
feature set, the security/routing/translation controls and vector bases, and `__ThisInstrEnc`. -/
def entryReadLocs : List Loc :=
  [.nzcv] ++
  ([PField.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .BTYPE, .ZA, .SM, .ALLINT, .SS, .IL, .EL,
    .nRW, .SP, .Q, .GE, .SSBS, .IT, .J, .T, .E, .M].map .pstate) ++
  [.field .FeatureImpl, .bBitVec_64 .SCR_EL3, .bBitVec_32 .SCR, .bBitVec_64 .HCR_EL2,
   .bBitVec_64 .SCTLR_EL1, .bBitVec_64 .SCTLR_EL2, .bBitVec_64 .SCTLR_EL3,
   .bBitVec_64 .GCSCR_EL1, .bBitVec_64 .GCSCR_EL2, .bBitVec_64 .GCSCR_EL3,
   .bBitVec_64 .VBAR_EL1, .bBitVec_64 .VBAR_EL2, .bBitVec_64 .VBAR_EL3,
   .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3, .field .«__ThisInstrEnc»]

end
public section
end
public section
/-- Every register field an entry query reads (as far as the transport needs it). -/
def readProj (r : Regs) :=
  (r.PSTATE, r.FeatureImpl, r.bank_BitVec_64 .SCR_EL3, r.bank_BitVec_32 .SCR, r.bank_BitVec_64 .HCR_EL2,
   r.bank_BitVec_64 .SCTLR_EL1, r.bank_BitVec_64 .SCTLR_EL2, r.bank_BitVec_64 .SCTLR_EL3,
   r.bank_BitVec_64 .GCSCR_EL1, r.bank_BitVec_64 .GCSCR_EL2, r.bank_BitVec_64 .GCSCR_EL3,
   r.bank_BitVec_64 .VBAR_EL1, r.bank_BitVec_64 .VBAR_EL2, r.bank_BitVec_64 .VBAR_EL3,
   r.bank_BitVec_64 .TCR_EL1, r.bank_BitVec_64 .TCR_EL2, r.bank_BitVec_64 .TCR_EL3, r.__ThisInstrEnc)
end

end IsaWitness.Std.Exception.Iesb
