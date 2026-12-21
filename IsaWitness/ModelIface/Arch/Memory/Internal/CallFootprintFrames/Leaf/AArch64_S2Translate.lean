/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_GetS2TTWParams
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_MemSwapTableDesc
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_S2Walk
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
    "IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.CallFootprintCore\
    .writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.Call\
    FootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitV\
    ec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootp\
    rintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bO\
    ption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWi\
    tness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootp\
    rintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,\
    IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootp\
    rintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.M\
    em.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.wri\
    teReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.\
    CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,Isa\
    Witness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.wri\
    teReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallF\
    ootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.\
    Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTake\
    n,IsaWitness.Std.Mem.CallFootprintFrames.abort_outside,IsaWitness.Std.Mem.CallFootprintFra\
    mes.a64S2Walk_outside,IsaWitness.Std.Mem.CallFootprintFrames.a64MemSwapTableDesc_outside,I\
    saWitness.Std.Mem.CallFootprintFrames.a64GetS2TTWParams_outside" in
source_projection_frame a64S2Translate_outside :
  (fun (x0 : FaultRecord) (x1 : AddressDescriptor) (x2 : Bool) (x3 : Option Int) (x4 : Bool)
      (x5 : AccessDescriptor) =>
    AArch64_S2Translate x0 x1 x2 x3 x4 x5) using memOutside

end IsaWitness.Std.Mem.CallFootprintFrames
