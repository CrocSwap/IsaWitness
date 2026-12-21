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
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.Xset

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
    To,IsaWitness.Std.Mem.UserSysFootprint.us_xset,IsaWitness.Std.Mem.UserSysFootprint.takeExcepti\
    on_us,IsaWitness.Std.Mem.HintFootprint.writeReg_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.\
    writeReg_bBitVec_128,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_56,IsaWitness.Std.Me\
    m.UserSysFootprint.writeReg_bBitVec_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,\
    IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFo\
    otprint.writeReg_bVector_BitVec_64_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitV\
    ec_64_7,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.U\
    serSysFootprint.writeReg_bVector_BitVec_32_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVec\
    tor_BitVec_32_31,IsaWitness.Std.Mem.UserSysFootprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFoot\
    printCore.occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,\
    IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem\
    .CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_\
    64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWi\
    tness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FP\
    SR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitne\
    ss.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_\
    EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.C\
    allFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame us_failTx1 :
  (fun (c : TMFailure) (r i : Bool) (re : BitVec 15) => FailTransaction__1 c r i re) using
      userSysOutside

end IsaWitness.Std.Mem.UserSysFootprint
