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
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.FailTx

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
    IsaWitness.Std.Mem.UserSysFootprint.us_failTx,IsaWitness.Std.Mem.UserSysFootprint.takeExceptio\
    n_us,IsaWitness.Std.Mem.HintFootprint.writeReg_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.w\
    riteReg_bBitVec_128,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_56,IsaWitness.Std.Mem\
    .UserSysFootprint.writeReg_bBitVec_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,I\
    saWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFoo\
    tprint.writeReg_bVector_BitVec_64_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVe\
    c_64_7,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.Us\
    erSysFootprint.writeReg_bVector_BitVec_32_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVect\
    or_BitVec_32_31,IsaWitness.Std.Mem.UserSysFootprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFootp\
    rintCore.occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem\
    .CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.\
    Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,I\
    saWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.wr\
    iteReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.\
    CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_6\
    4,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWit\
    ness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPS\
    R,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFoo\
    tprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_E\
    L1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFoo\
    tprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.Ca\
    llFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame us_cts :
  (fun (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (read : BitVec 1) =>
      CheckTransactionalSystemAccess op0 op1 crn crm op2 read) using userSysOutside

end IsaWitness.Std.Mem.UserSysFootprint
