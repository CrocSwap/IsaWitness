/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.HintFootprint.Shared

/-!
# Frame for HINT (`UserSysOp.hint`)

`execute_aarch64_instrs_system_hints` writes the memory-call write set (exception entry for WFx
traps and SError,
X16 for CHKFEAT) and also `EventRegister` (SEVL sets it; WFE clears it), which is not a user
location.
`hintWrites` is `memCallWrites` plus that one bit. burn-1.
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Mem.CallFootprintExtraFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.HintFootprint

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.HintFootprint.takeException_hint,IsaWitness.Std.Mem.HintFootprint.writeReg\
    _bBitVec_1,IsaWitness.Std.Mem.CallFootprintCore.occLabel_outside,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PSTATE,IsaWitness.Std.Mem.C\
    allFootprintCore.writeReg_Z,IsaWitness.Std.Mem.CallFootprintCore.writeReg_P,IsaWitness.Std.Mem\
    .CallFootprintCore.writeReg_bBitVec_2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_8,\
    IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_32,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBool,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bOption_InterruptID\
    ,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_32,IsaWitness.Std.Mem.CallFoo\
    tprintCore.writeReg_bVector_BitVec_64_64,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector\
    _Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BTypeNext,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_Branchtypetaken,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPCR,IsaWitness\
    .Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PMUEven\
    tAccumulator,IsaWitness.Std.Mem.CallFootprintCore.writeReg_RC,IsaWitness.Std.Mem.CallFootprint\
    Core.writeReg_SPESampleOpType,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL0,IsaWitness.\
    Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL2\
    ,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL3,IsaWitness.Std.Mem.CallFootprintCore.wri\
    teReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FFR,IsaWitness.Std.Mem.CallFootprin\
    tCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_ZA,IsaWitness.Std.Mem.CallFoot\
    printCore.writeReg_BranchTaken" in
source_projection_frame hint_outside :
  (fun (op : SystemHintOp) => execute_aarch64_instrs_system_hints op) using hintOutside


end IsaWitness.Std.Mem.HintFootprint
