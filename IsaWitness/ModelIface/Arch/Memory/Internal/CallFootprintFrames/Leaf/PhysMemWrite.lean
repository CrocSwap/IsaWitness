/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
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
    iteReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootp\
    rintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_b\
    BitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprint\
    Core.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore\
    .writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,I\
    saWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.wr\
    iteReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.C\
    allFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulat\
    or,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.write\
    Reg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.Ca\
    llFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTA\
    TE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writ\
    eReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_BranchTaken,IsaWitness.Std.Mem.CallFootprintFrames.abort_outside,IsaWitness.Std.Mem.C\
    allFootprintFrames.translate_outside" in
source_projection_frame physMemWrite_outside :
  (fun (x0 : AddressDescriptor) (size : Nat) (x2 : AccessDescriptor)
      (x3 : Option ArmFull.TranslationInfo) (x4 : BitVec (8 * size)) =>
    PhysMemWrite x0 size x2 x3 x4) using memOutside

end IsaWitness.Std.Mem.CallFootprintFrames
