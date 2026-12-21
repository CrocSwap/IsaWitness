/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
-- Track B leaf frame: proved once here, cited by exact root from the lane's frames.
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.BrbeBranch
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.Cts

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Mem.CallFootprintExtraFrames IsaWitness.Std.Mem.HintFootprint
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem.UserSysFootprint

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.UserSysFootprint.us_brbe,IsaWitness.Std.Mem.UserSysFootprint.us_restoreTx,\
    IsaWitness.Std.Mem.UserSysFootprint.us_hintBranch,IsaWitness.Std.Mem.UserSysFootprint.us_branc\
    hAddr,IsaWitness.Std.Mem.UserSysFootprint.us_spe,IsaWitness.Std.Mem.UserSysFootprint.us_branch\
    To,IsaWitness.Std.Mem.UserSysFootprint.us_xset,IsaWitness.Std.Mem.UserSysFootprint.us_failTx1,\
    IsaWitness.Std.Mem.UserSysFootprint.us_failTx,IsaWitness.Std.Mem.UserSysFootprint.us_cts,IsaWi\
    tness.Std.Mem.UserSysFootprint.takeException_us,IsaWitness.Std.Mem.HintFootprint.writeReg_bBit\
    Vec_1,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_128,IsaWitness.Std.Mem.UserSysFootp\
    rint.writeReg_bBitVec_56,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_16,IsaWitness.St\
    d.Mem.UserSysFootprint.writeReg_bBitVec_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector\
    _BitVec_64_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_4,IsaWitness.Std.\
    Mem.UserSysFootprint.writeReg_bVector_BitVec_64_7,IsaWitness.Std.Mem.UserSysFootprint.writeReg\
    _bVector_BitVec_32_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_4,IsaWitn\
    ess.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_31,IsaWitness.Std.Mem.UserSysFootprint\
    .writeReg_fZT0,IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.M\
    em.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std\
    .Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVe\
    c_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintC\
    ore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem\
    .CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_Interru\
    ptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVe\
    ctor_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWit\
    ness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMU\
    EventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootp\
    rintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitn\
    ess.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP\
    _EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore\
    .writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFoot\
    printCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.Call\
    FootprintCore.writeReg_BranchTaken" in
source_projection_frame us_csa :
  (fun (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : BitVec 5) (read
      : BitVec 1) => AArch64_CheckSystemAccess op0 op1 crn crm op2 rt read) using userSysOutside

end IsaWitness.Std.Mem.UserSysFootprint
