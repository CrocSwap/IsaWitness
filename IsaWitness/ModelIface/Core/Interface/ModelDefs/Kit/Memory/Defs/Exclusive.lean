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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.Exclusive` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.MemStep IsaWitness.Std.Mem
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def exclArBit (acqrel : Bool) : BitVec 1 :=
  if acqrel then 1#1 else 0#1

/-- Helper for `if SPESampleInFlight then SPESetDataVirtualAddress addr else pure ()`. -/
def speSetDataVATail (addr : BitVec 64) (k : Prog) : Prog :=
  .test (fun s => Register.SPESampleInFlight.get s.regs)
    (.call (fun _ => .profile (.speSetDataVA addr)) fun _ => k)
    k

def exclBaseProg (Rn : BitVec 5) (rn_unknown : Bool) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then baseProg Rn k
  else if rn_unknown then .choose 6 (.bits 64) k
  else baseProg Rn k

def exclStoreSingleProg (acqrel : Bool) (dsz : Nat) (rn_unknown rt_unknown : Bool)
    (Rn Rs Rt : BitVec 5) : Prog :=
  .bump 4435 <| .bump 4436 <|
  accExLDSTProg .MemOp_STORE acqrel (Rn.toNat != 31) fun acc =>
  exclBaseProg Rn rn_unknown fun addr =>
  (if rt_unknown then
    Prog.choose 6 (.bits dsz)
   else
    Prog.peek (storeData dsz Rt)) fun d =>
  .call (fun _ => .mem (.exclusivePass addr (dbytes dsz))) fun pass =>
    if pass then
      .call (fun _ => .mem (.write addr (dbytes dsz) acc (Sail.BitVec.castWidth d))) fun _ =>
      .choose 2887 (.bits 1) fun status =>
        setX Rs (Sail.BitVec.zeroExtend status 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false)
    else
      speSetDataVATail addr
        (setX Rs (Sail.BitVec.zeroExtend 1#1 64)
          (speExtendedTail (exclArBit acqrel) 1#1 0#1 false))

end IsaWitness.Std.LdstKit
