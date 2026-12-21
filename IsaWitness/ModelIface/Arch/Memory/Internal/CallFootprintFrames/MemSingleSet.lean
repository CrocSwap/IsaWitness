/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.PhysMemWrite
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.HandleExternalWriteAbort
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.MemHasTransactionalAccess
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_AccessIsTagChecked
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.SPESampleLoadStore
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_TagCheckFault
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_CheckTag
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.AlignmentFault
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.TakeException.FailTx
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprintFrames.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Abort
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Translate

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
    aWitness.Std.Mem.CallFootprintFrames.translate_outside,IsaWitness.Std.Mem.CallFootprintExtraF\
    rames.failTransaction_outside,IsaWitness.Std.Mem.CallFootprintFrames.alignmentFault_outside,I\
    saWitness.Std.Mem.CallFootprintFrames.a64CheckTag_outside,IsaWitness.Std.Mem.CallFootprintFra\
    mes.a64TagCheckFault_outside,IsaWitness.Std.Mem.CallFootprintFrames.sPESampleLoadStore_outsid\
    e,IsaWitness.Std.Mem.CallFootprintFrames.a64AccessIsTagChecked_outside,IsaWitness.Std.Mem.Cal\
    lFootprintFrames.memHasTransactionalAccess_outside,IsaWitness.Std.Mem.CallFootprintFrames.han\
    dleExternalWriteAbort_outside,IsaWitness.Std.Mem.CallFootprintFrames.physMemWrite_outside" in
source_projection_frame memSingleSet_outside :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (a b : Bool)
    (v : BitVec (size * 8)) => AArch64_MemSingle_set__1 va size acc a b v) using memOutside

end IsaWitness.Std.Mem.CallFootprintFrames
