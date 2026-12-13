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
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.AddSubExtend.Extend.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Forms.AddSubExtend
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.AddSubShift (rd64)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def widthOf : ExtendType → Nat
  | .ExtendType_UXTB | .ExtendType_SXTB => 8
  | .ExtendType_UXTH | .ExtendType_SXTH => 16
  | .ExtendType_UXTW | .ExtendType_SXTW => 32
  | .ExtendType_UXTX | .ExtendType_SXTX => 64

def kind (bits : BitVec 3) : ExtendType :=
  match bits with
  | 0#3 => .ExtendType_UXTB
  | 1#3 => .ExtendType_UXTH
  | 2#3 => .ExtendType_UXTW
  | 3#3 => .ExtendType_UXTX
  | 4#3 => .ExtendType_SXTB
  | 5#3 => .ExtendType_SXTH
  | 6#3 => .ExtendType_SXTW
  | _ => .ExtendType_SXTX

def hiIndex (w : Nat) (ext : ExtendType) (amount : Nat) : Int :=
  min (widthOf ext : Int) ((w : Int) - (amount : Int)) - 1

def seed {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) :
    BitVec ((Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) + Sail.Int.toNatChecked (amount :
        Int)) :=
  Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (hiIndex w ext amount)) 0 +++
    Zeros (n := Sail.Int.toNatChecked (amount : Int))

end IsaWitness.Std.Forms.AddSubExtend
