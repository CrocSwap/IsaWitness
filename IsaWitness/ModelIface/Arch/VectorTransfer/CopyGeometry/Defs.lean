/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.VectorPermute.Layout.Defs

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.SimdReg
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorTransfer

omit hMF in
inductive ElemSize where
  | byte | half | word | double
  deriving DecidableEq

namespace ElemSize

omit hMF in
def tag : ElemSize → Nat
  | .byte => 0
  | .half => 1
  | .word => 2
  | .double => 3

omit hMF in
def bits (size : ElemSize) : Nat := 8 <<< size.tag

omit hMF in
def decode (imm : BitVec 5) : Option ElemSize :=
  if imm.getLsbD 0 then some .byte
  else if imm.getLsbD 1 then some .half
  else if imm.getLsbD 2 then some .word
  else if imm.getLsbD 3 then some .double
  else none

omit hMF in
def lane (size : ElemSize) (imm : BitVec 5) : Nat :=
  imm.toNat / (2 ^ (size.tag + 1))

omit hMF in
def otherLane (size : ElemSize) (imm : BitVec 4) : Nat :=
  imm.toNat / (2 ^ size.tag)

omit hMF in
def indexedWidth (imm : BitVec 5) : Nat := dataSize (decide (16 ≤ imm.toNat))
omit hMF in
def otherWidth (imm : BitVec 4) : Nat := dataSize (decide (8 ≤ imm.toNat))

omit hMF in
def dupWidth (size : ElemSize) (scalar wide : Bool) : Nat :=
  if scalar then size.bits else dataSize wide

omit hMF in
def dupCount (size : ElemSize) (scalar wide : Bool) : Nat :=
  size.dupWidth scalar wide / size.bits

end ElemSize
end IsaWitness.Std.Forms.VectorTransfer
