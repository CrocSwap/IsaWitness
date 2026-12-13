/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.Writeback.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- Write the base register: SP (`Rn = 31`) or `X[n]`. -/
@[expose]
def setBase (Rn : BitVec 5) (v : BitVec 64) (k : Prog) : Prog :=
  if Rn.toNat = 31 then setSP v k else setX Rn v k

/-- The writeback (when `wb`), then the SPE tail. With `wbU` the new base is UNKNOWN
  (`__UNKNOWN_bits`, site 6). -/
@[expose]
def wbTail (Rn : BitVec 5) (wb wbU : Bool) (a : BitVec 64) : Prog :=
  if wb then
    if wbU then .choose 6 (.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) fun v =>
      setBase Rn (Sail.BitVec.castWidth v) speTail
    else setBase Rn a speTail
  else speTail

/-- A load: the access at the base plus offset (pre-index, unsigned offset) or the base
(post-index), the register
write, then the writeback of base plus offset (when `wb`). -/
@[expose]
def loadProg (l1 l2 : Nat) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec
    64) (post wb wbU tc : Bool) :
    Prog :=
  .bump l1 <| .bump l2 <|
  accGPRProg .MemOp_LOAD false false tc fun acc =>
  baseProg Rn fun base =>
  .call (fun _ => .mem (.read (if post then base else base + offset) (dbytes dsz) acc)) fun d =>
    setX Rt (loadVal dsz regsize signed (Sail.BitVec.castWidth d)) (wbTail Rn wb wbU (base +
        offset))

/-- The store data: `X[t]`, or UNKNOWN (site 6) when the decode's writeback-overlap choice says so.
  -/
@[expose]
def storeDataProg (dsz : Nat) (Rt : BitVec 5) (rtU : Bool) (k : BitVec dsz → Prog) : Prog :=
  if rtU then
      .choose 6 (.bits (Sail.Int.toNatChecked (dsz : Int))) fun v => k (Sail.BitVec.castWidth v)
  else .peek (storeData dsz Rt) k

@[expose]
def storeProg (l1 l2 : Nat) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64) (post wb wbU rtU tc
    : Bool) : Prog :=
  .bump l1 <| .bump l2 <|
  accGPRProg .MemOp_STORE false false tc fun acc =>
  baseProg Rn fun base =>
  storeDataProg dsz Rt rtU fun d =>
  .call (fun _ => .mem (.write (if post then base else base + offset) (dbytes dsz) acc
                    (Sail.BitVec.castWidth d)))
    fun _ => wbTail Rn wb wbU (base + offset)

end IsaWitness.Std.LdstKit
