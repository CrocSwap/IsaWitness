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
    "IsaWitness.Std.Mem.UserSysFootprint.takeException_us,IsaWitness.Std.Mem.HintFootprint.writeRe\
    g_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_128,IsaWitness.Std.Mem.UserSy\
    sFootprint.writeReg_bBitVec_56,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_16,IsaWitn\
    ess.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_b\
    Vector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_4,IsaWitnes\
    s.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_7,IsaWitness.Std.Mem.UserSysFootprint.wr\
    iteReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_4,I\
    saWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_31,IsaWitness.Std.Mem.UserSysFoo\
    tprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.\
    CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitne\
    ss.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_\
    bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFoot\
    printCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.S\
    td.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_I\
    nterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.M\
    em.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeR\
    eg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.\
    CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,\
    IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeR\
    eg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,I\
    saWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.write\
    Reg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.Ca\
    llFootprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_BranchTaken" in
theorem us_brbe (bt : BranchType) (c : Bool) (t : BitVec 64) :
    ObservationFrame.Preserves userSysOutside (BRBEBranch bt c t) :=
  outside_mono (fun _ hw => List.mem_append_left _ (List.mem_append_left _ hw)) (brbeBranch_outside
      bt c t)

end IsaWitness.Std.Mem.UserSysFootprint
