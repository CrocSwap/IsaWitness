/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.Single.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep IsaWitness.Std.Mem
    IsaWitness.Std.MemStep
open IsaWitness.Std.Forms.AddSubShift
set_option autoImplicit false
set_option linter.unusedSimpArgs false
@[expose]
def xFp (d : BitVec 5) : Footprint := if h : d.toNat < 31 then [.gpr ⟨d.toNat, h⟩] else []

@[expose]
def spFp : Footprint := [.field .SP_EL0]

/-- `SPESampleGeneralPurposeLoadStore`: register writes only. -/
@[expose]
def speGPR (r : Regs) : Regs :=
  let r := Register.SPESampleClass.set 0b01#2 r
  let r := Register.SPESampleSubclass.set
    (Sail.BitVec.updateSubrange (Register.SPESampleSubclass.get r) 7 1 (Zeros (n := 7))) r
  Register.SPESampleSubclassValid.set true r

@[expose]
def speFp : Footprint :=
  [.bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass, .bBool .SPESampleSubclassValid]

/-- The base address: SP after the alignment check, or `X[n]`. -/
@[expose]
def baseProg (Rn : BitVec 5) (k : BitVec 64 → Prog) : Prog :=
  if Rn.toNat = 31 then spCheckProg (.peek (fun r => r.SP_EL0) k) else .peek (rd64 Rn) k

/-- The transfer size in bytes, as the model computes it from `datasize`. -/
@[expose]
def dbytes (datasize : Nat) : Nat := Int.toNatChecked ((datasize : Int).ediv 8)

/-- The value a load writes to the 64-bit register: `X_set t regsize` of the extended data, as the
  model computes it. -/
@[expose]
def loadVal (dsz regsize : Nat) (signed : Bool) (data : BitVec dsz) : BitVec 64 :=
  if regsize = 64 then
    Sail.BitVec.castWidth (if signed then sign_extend data 64 else Sail.BitVec.zeroExtend data 64)
  else
    Sail.BitVec.zeroExtend
      (Sail.BitVec.castWidth (if signed then sign_extend data 32 else
          Sail.BitVec.zeroExtend data 32) : BitVec 32) 64

/-- The data a store reads: `X_read t dsz`, as the register-read specs give it for each size. -/
@[expose]
def storeData (dsz : Nat) (Rt : BitVec 5) (r : Regs) : BitVec dsz :=
  if dsz = 8 then
    Sail.BitVec.castWidth (if Rt.toNat = 31 then 0#8 else
        BitVec.extractLsb 7 0 ((r.gpr[Rt.toNat]?).getD 0))
  else if dsz = 16 then
    Sail.BitVec.castWidth (if Rt.toNat = 31 then 0#16 else
        BitVec.extractLsb 15 0 ((r.gpr[Rt.toNat]?).getD 0))
  else if dsz = 32 then
    Sail.BitVec.castWidth (if Rt.toNat = 31 then 0#32 else
        BitVec.extractLsb 31 0 ((r.gpr[Rt.toNat]?).getD 0))
  else Sail.BitVec.castWidth (if Rt.toNat = 31 then 0#64 else (r.gpr[Rt.toNat]?).getD 0)

end IsaWitness.Std.LdstKit
