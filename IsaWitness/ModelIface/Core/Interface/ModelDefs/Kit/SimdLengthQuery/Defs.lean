/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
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
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.SimdLengthQuery.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.SimdLength
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
def lengthSites (stream : Bool) (r : Regs) : List Nat :=
  (if stream then 606 else 602) :: (hostSites r ++ hostSites r ++ if hostAt r then [] else
      el2Sites r)

def lengthSetup (stream : Bool) (p : Prog) : Prog :=
  .bump (if stream then 606 else 602) <|
    askHost fun _ => askHost fun host => if host then p else askEL2 (fun _ => p)

def len1 (stream : Bool) (r : Regs) : BitVec 4 :=
  if stream then _get_SMCR_EL1_Type_LEN (Register.SMCR_EL1.get r)
  else _get_ZCR_EL1_Type_LEN (Register.ZCR_EL1.get r)

def len2 (stream : Bool) (r : Regs) : BitVec 4 :=
  if stream then _get_SMCR_EL2_Type_LEN (Register.SMCR_EL2.get r)
  else _get_ZCR_EL2_Type_LEN (Register.ZCR_EL2.get r)

def len3 (stream : Bool) (r : Regs) : BitVec 4 :=
  if stream then _get_SMCR_EL3_Type_LEN (Register.SMCR_EL3.get r)
  else _get_ZCR_EL3_Type_LEN (Register.ZCR_EL3.get r)

def index (stream : Bool) (r : Regs) : Nat :=
  let guest := if el2At r then min (len1 stream r).toNat (len2 stream r).toNat else
      (len1 stream r).toNat
  let host := if hostAt r then (len2 stream r).toNat else guest
  if hasEL3 r then min host (len3 stream r).toNat else host

def lengthAtMode (stream : Bool) (r : Regs) : Int :=
  roundedLength ((index stream r + 1) * 128 : Int)
    (if stream then Register.__max_implemented_smeveclen.get r else
        maximumNonStreamingVectorLength r)

def lengthAt (r : Regs) : Int := lengthAtMode (streaming r) r

end IsaWitness.Std.SimdLength
