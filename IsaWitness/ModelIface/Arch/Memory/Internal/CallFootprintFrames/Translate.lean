/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.SPEStopCounter
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.SPEStartCounter
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.end_translation
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.start_translation
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_GetTranslationStartInfo
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.GranuleProtectionCheck
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_CheckDebug
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_FullTranslate
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Abort

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.CallFootprintCore
set_option autoImplicit false

namespace IsaWitness.Std.Mem.CallFootprintFrames

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.wr\
    iteReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFoo\
    tprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitn\
    ess.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeR\
    eg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.CallFoot\
    printCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID,Isa\
    Witness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_B\
    ool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEve\
    ntAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitne\
    ss.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP\
    _EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCor\
    e.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFo\
    otprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.C\
    allFootprintCore.writeReg_BranchTaken,IsaWitness.Std.Mem.CallFootprintFrames.abort_outside,Is\
    aWitness.Std.Mem.CallFootprintFrames.a64FullTranslate_outside,IsaWitness.Std.Mem.CallFootprin\
    tFrames.a64CheckDebug_outside,IsaWitness.Std.Mem.CallFootprintFrames.granuleProtectionCheck_o\
    utside,IsaWitness.Std.Mem.CallFootprintFrames.a64GetTranslationStartInfo_outside,IsaWitness.S\
    td.Mem.CallFootprintFrames.start_translation_outside,IsaWitness.Std.Mem.CallFootprintFrames.e\
    nd_translation_outside,IsaWitness.Std.Mem.CallFootprintFrames.sPEStartCounter_outside,IsaWitn\
    ess.Std.Mem.CallFootprintFrames.sPEStopCounter_outside" in
source_projection_frame translate_outside :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) =>
    AArch64_TranslateAddress va acc aligned size) using memOutside

end IsaWitness.Std.Mem.CallFootprintFrames
