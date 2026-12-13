/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.SIMDFPPairLoad.Defs`
that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def readVectorPair (size : VectorTransferSize) (address : BitVec 64) (acc : AccessDescriptor)
    (k : BitVec size.bits → BitVec size.bits → Prog) : Prog :=
  .call (fun _ => .mem (.read (BitVec.addInt address 0) size.bytes acc)) fun left =>
  .call (fun _ => .mem (.read (BitVec.addInt address (size.bytes : Int)) size.bytes acc)) fun
      right =>
    k left right

def pairUnknown (size : VectorTransferSize) (unknown : Bool) (left right : BitVec size.bits)
    (k : BitVec size.bits → BitVec size.bits → Prog) : Prog :=
  if unknown then
    .choose 6 (.bits size.bits) (fun v => .choose 6 (.bits size.bits) (k v))
  else k left right

def writeVectorPair (rt rt2 : Fin 32) {bits : Nat} (v w : BitVec bits) (next : Prog) : Prog :=
  (SimdReg.writeV rt (fun _ => v)).thenProg ((SimdReg.writeV rt2 (fun _ => w)).thenProg next)

def ldrVectorPairProg (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5) (rt rt2
    : Fin 32)
    (offset : BitVec 64) (unknown : Bool) : Prog :=
  pairPrefix mode .MemOp_LOAD rn (fun acc base =>
    readVectorPair size.transfer (mode.accessAddress base offset) acc (fun left right =>
    pairUnknown size.transfer unknown left right (fun v w =>
    writeVectorPair rt rt2 v w (vectorPairExit mode rn (base + offset)))))

end IsaWitness.Std.LdstKit
