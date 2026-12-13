/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.SimdReg.Defs` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.SimdReg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
def Width (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128

def readV (i : Fin 32) (n : Nat) (r : Regs) : BitVec n :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb r._Z[i] (n - 1) 0)

def updateZ (i : Fin 32) (value : BitVec 2048) (r : Regs) : Regs :=
  { r with _Z := r._Z.set i value }

def updatedZValue {n : Nat} (old : BitVec 2048) (value : BitVec n) (vlen : Int) (zeroUpper : Bool) :
    BitVec 2048 :=
  if zeroUpper then value.zeroExtend 2048
  else Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old
    (Sail.Int.toNatChecked (vlen - 1)) 0
    (Sail.BitVec.castWidth (value.zeroExtend (Sail.Int.toNatChecked vlen))))

end IsaWitness.Std.SimdReg
