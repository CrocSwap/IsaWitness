/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SystemAccessTrap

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
    "IsaWitness.Std.Mem.CallFootprintExtraFrames.takeException_outside,IsaWitness.Std.Mem.CallFoot\
    printExtraFrames.systemAccessTrap_outside,IsaWitness.Std.Mem.CallFootprintCore.occLabel_outsid\
    e,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.write\
    Reg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCor\
    e.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWit\
    ness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeR\
    eg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCo\
    re.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_6\
    4_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNex\
    t,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,I\
    saWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintC\
    ore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.Ca\
    llFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,\
    IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg\
    _ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame checkSupervisorTrap_outside :
  (fun (imm : BitVec 16) => AArch64_CheckForSVCTrap imm) using memOutside

end IsaWitness.Std.Mem.CallFootprintExtraFrames
