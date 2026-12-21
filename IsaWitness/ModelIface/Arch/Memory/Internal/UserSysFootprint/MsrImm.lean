/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.Csa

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
    tness.Std.Mem.UserSysFootprint.us_csa,IsaWitness.Std.Mem.UserSysFootprint.takeException_us,Isa\
    Witness.Std.Mem.HintFootprint.writeReg_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.writeReg_\
    bBitVec_128,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_56,IsaWitness.Std.Mem.UserSys\
    Footprint.writeReg_bBitVec_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,IsaWitnes\
    s.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFootprint.w\
    riteReg_bVector_BitVec_64_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_7,I\
    saWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.UserSysFoo\
    tprint.writeReg_bVector_BitVec_32_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVe\
    c_32_31,IsaWitness.Std.Mem.UserSysFootprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFootprintCore\
    .occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFoo\
    tprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.\
    CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_b\
    BitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFoot\
    printCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem\
    .CallFootprintCore.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_\
    bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWit\
    ness.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.w\
    riteReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std\
    .Mem.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWit\
    ness.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCo\
    re.writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWi\
    tness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_\
    SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCo\
    re.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame msrImm_outside :
  (fun (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (field : PSTATEField) (operand : BitVec
      4) => (UserSysOp.msrImm op1 crm op2 field operand).run) using userSysOutside

end IsaWitness.Std.Mem.UserSysFootprint
