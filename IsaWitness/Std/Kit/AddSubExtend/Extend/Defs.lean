/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.AddSubShift.Core.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
open IsaWitness.Std.Forms.AddSubShift (rd64 rd32)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.AddSubExtend

def widthOf : ExtendType → Nat
  | .ExtendType_UXTB | .ExtendType_SXTB => 8
  | .ExtendType_UXTH | .ExtendType_SXTH => 16
  | .ExtendType_UXTW | .ExtendType_SXTW => 32
  | .ExtendType_UXTX | .ExtendType_SXTX => 64

def unsigned : ExtendType → Bool
  | .ExtendType_UXTB | .ExtendType_UXTH | .ExtendType_UXTW | .ExtendType_UXTX => true
  | _ => false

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
    BitVec ((Sail.Int.toNatChecked (hiIndex w ext amount) - 0 + 1) + Sail.Int.toNatChecked (amount : Int)) :=
  Sail.BitVec.extractLsb v (Sail.Int.toNatChecked (hiIndex w ext amount)) 0 +++
    Zeros (n := Sail.Int.toNatChecked (amount : Int))

def regValue {w : Nat} (ext : ExtendType) (amount : Nat) (v : BitVec w) : BitVec w :=
  if unsigned ext then Sail.BitVec.zeroExtend (seed ext amount v) w else sign_extend (seed ext amount v) w

def extendSites : List Nat := [2457, 2458]

end IsaWitness.Std.Forms.AddSubExtend
