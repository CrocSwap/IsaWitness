/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.Atomic` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def atomicArBit (acquire release : Bool) : BitVec 1 :=
  if acquire || release then 1#1 else 0#1

def atomicLdProg (acquire release isLoad : Bool) (op : MemAtomicOp) (dsz regsize : Nat)
    (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4367 <|
  accAtomicOpProg op acquire release (Rn.toNat != 31) fun acc =>
  .peek (storeData dsz Rs) fun val =>
  baseProg Rn fun addr =>
  .choose 6 (.bits dsz) fun cmpVal =>
  .call (fun _ => .mem (.atomic addr cmpVal val { acc with noret := Rt.toNat == 31 })) fun d =>
    (if (Rt.toNat != 31 : Bool) then
      setX Rt (loadVal dsz regsize false d)
        (speExtendedTail (atomicArBit acquire release) 0#1 1#1 isLoad)
     else
      speExtendedTail (atomicArBit acquire release) 0#1 1#1 isLoad)

end IsaWitness.Std.LdstKit
