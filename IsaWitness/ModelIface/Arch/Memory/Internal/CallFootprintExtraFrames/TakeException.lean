/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.ReportException
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.BrbeException
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.CheckCatch
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.SError
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.ZeroSVE
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.FailTx
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.Edscr
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.SpsrSet
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.DebugState
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.ZeroUppers
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.ResetSVE
public import
    IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.BranchTo
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore IsaWitness.Std.Mem.CallFootprintFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.CallFootprintExtraFrames

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.CallFootprintExtraFrames.reportException_outside,IsaWitness.Std.Mem.CallFo\
    otprintExtraFrames.brbeException_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.checkExce\
    ptionCatch_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.takeUnmaskedSError_outside,IsaW\
    itness.Std.Mem.CallFootprintExtraFrames.maybeZeroSVEUppers_outside,IsaWitness.Std.Mem.CallFoot\
    printExtraFrames.failTransaction_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.updateEDS\
    CRFields_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.spsrSet64_outside,IsaWitness.Std.\
    Mem.CallFootprintExtraFrames.takeExceptionInDebugState_outside,IsaWitness.Std.Mem.CallFootprin\
    tExtraFrames.maybeZeroRegisterUppers_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.reset\
    SVEState_outside,IsaWitness.Std.Mem.CallFootprintExtraFrames.branchTo64_outside,IsaWitness.Std\
    .Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaW\
    itness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg\
    _Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeR\
    eg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWi\
    tness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_b\
    Int,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallF\
    ootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVect\
    or_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.M\
    em.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchty\
    petaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCor\
    e.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.S\
    td.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOp\
    Type,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore\
    .writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallF\
    ootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.S\
    td.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitn\
    ess.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branch\
    Taken" in
source_projection_frame takeException_outside :
  (fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) =>
    AArch64_TakeException el rec ret off) using memOutside

end IsaWitness.Std.Mem.CallFootprintExtraFrames
