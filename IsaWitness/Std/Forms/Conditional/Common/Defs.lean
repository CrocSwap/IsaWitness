/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.AddSubShift.Core
public import IsaWitness.Std.Base.Decode.Binding

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.Conditional

def holds (cond : BitVec 4) (p : ProcState) : Bool :=
  let base :=
    match cond.extractLsb' 1 3 with
    | 0#3 => p.Z == 1#1
    | 1#3 => p.C == 1#1
    | 2#3 => p.N == 1#1
    | 3#3 => p.V == 1#1
    | 4#3 => (p.C == 1#1) && (p.Z == 0#1)
    | 5#3 => p.N == p.V
    | 6#3 => (p.N == p.V) && (p.Z == 0#1)
    | _ => true
  if cond.getLsbD 0 && (cond != 15#4) then !base else base

def readsList : List Loc :=
  [.nzcv, .bBool .SPESampleInFlight, .bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass] ++
    AddSubShift.readsList

def eventBits (taken : Bool) (old : BitVec 64) : BitVec 64 :=
  BitVec.update old 6 (Bit (if !taken then 1#1 else 0#1))

def subclassBits (old : BitVec 8) : BitVec 8 := BitVec.update old 0 (Bit 1#1)

def recordSample (taken : Bool) (r : Regs) : Regs :=
  Register.SPESampleOpType.set .OpType_Other <|
    Register.SPESampleClass.set 0#2 <|
    Register.SPESampleSubclass.set (subclassBits (Register.SPESampleSubclass.get r)) <|
    Register.SPESampleEvents.set (eventBits taken (Register.SPESampleEvents.get r)) r

def sampleFootprint : Footprint :=
  [.bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .field .SPESampleOpType]

end IsaWitness.Std.Forms.Conditional
