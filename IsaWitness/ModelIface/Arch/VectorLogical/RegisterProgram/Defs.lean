/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorLogical

@[expose] def dataSize (wide : Bool) : Nat := if wide then 128 else 64

omit hMF in
inductive MaskOp where
  | and
  | or

@[expose] def MaskOp.model : MaskOp → LogicalOp
  | .and => .LogicalOp_AND
  | .or => .LogicalOp_ORR

@[expose] def maskValue (op : MaskOp) (invert wide : Bool) (n m : Fin 32) (r : Regs) : BitVec
    (dataSize wide) :=
  let left := readV n (dataSize wide) r
  let right := readV m (dataSize wide) r
  let right := if invert then ~~~right else right
  match op with
  | .and => left &&& right
  | .or => left ||| right

@[expose] def maskSites : List Nat := [3956]

@[expose] noncomputable def maskModel (op : MaskOp) (invert wide : Bool) (d n m : Fin 32) : SailM
    Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr
    d.val (dataSize wide) invert m.val n.val op.model

@[expose] def bitValue (op : VBitOp) (wide : Bool) (d n m : Fin 32) (r : Regs) : BitVec (dataSize
    wide) :=
  let dest := readV d (dataSize wide) r
  let left := readV n (dataSize wide) r
  let right := readV m (dataSize wide) r
  match op with
  | .VBitOp_VEOR => right ^^^ left
  | .VBitOp_VBSL => right ^^^ ((right ^^^ left) &&& dest)
  | .VBitOp_VBIT => dest ^^^ ((dest ^^^ left) &&& right)
  | .VBitOp_VBIF => dest ^^^ ((dest ^^^ left) &&& ~~~right)

@[expose] def bitSites : List Nat := [3997, 3998, 3999]

@[expose] noncomputable def bitModel (op : VBitOp) (wide : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor
    d.val (dataSize wide) m.val n.val op

end IsaWitness.Std.Forms.VectorLogical
