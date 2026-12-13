/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Forms.Conditional.Common.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Forms.Conditional
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
def eventBits (taken : Bool) (old : BitVec 64) : BitVec 64 :=
  BitVec.update old 6 (Bit (if !taken then 1#1 else 0#1))

def subclassBits (old : BitVec 8) : BitVec 8 := BitVec.update old 0 (Bit 1#1)

def recordSample (taken : Bool) (r : Regs) : Regs :=
  Register.SPESampleOpType.set .OpType_Other <|
    Register.SPESampleClass.set 0#2 <|
    Register.SPESampleSubclass.set (subclassBits (Register.SPESampleSubclass.get r)) <|
    Register.SPESampleEvents.set (eventBits taken (Register.SPESampleEvents.get r)) r

def sampleFootprint : Footprint :=
  [.bBitVec_64 .SPESampleEvents, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .field
      .SPESampleOpType]

end IsaWitness.Std.Forms.Conditional
