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
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.BranchAddr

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
    hAddr,IsaWitness.Std.Mem.UserSysFootprint.takeException_us,IsaWitness.Std.Mem.HintFootprint.wr\
    iteReg_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_128,IsaWitness.Std.Mem.U\
    serSysFootprint.writeReg_bBitVec_56,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_16,Is\
    aWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,IsaWitness.Std.Mem.UserSysFootprint.write\
    Reg_bVector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_4,IsaW\
    itness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_7,IsaWitness.Std.Mem.UserSysFootpri\
    nt.writeReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_3\
    2_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_31,IsaWitness.Std.Mem.UserS\
    ysFootprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std\
    .Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWi\
    tness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,Isa\
    Witness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writ\
    eReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitn\
    ess.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOpt\
    ion_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.\
    Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std\
    .Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_\
    FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_\
    EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.M\
    em.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.S\
    td.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame us_spe :
  (fun (k : Nat) (t : BitVec k) (bt : BranchType) (c tk : Bool) => SPEBranch t bt c tk) using
      userSysOutside

end IsaWitness.Std.Mem.UserSysFootprint
