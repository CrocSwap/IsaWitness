/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorPermute.Program.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Forms.VectorPermute

def sites (mode : Mode) : List Nat :=
  match mode with
  | .transpose => [5020]
  | .unzip => [5029]
  | .zip => [5032]

def site (mode : Mode) : Nat :=
  match mode with
  | .transpose => 5020
  | .unzip => 5029
  | .zip => 5032

def value {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool) (n m : Fin 32) (r : Regs) :
    BitVec (dataSize wide) :=
  math mode l high (readV n _ r) (readV m _ r)

noncomputable def model {wide : Bool} (mode : Mode) (l : Layout wide) (high : Bool)
    (d n m : Fin 32) : SailM Unit :=
  match mode with
  | .transpose => execute_aarch64_instrs_vector_transfer_vector_permute_transpose d.val
      (dataSize wide) l.bits m.val n.val l.pairs high.toNat
  | .unzip => execute_aarch64_instrs_vector_transfer_vector_permute_unzip d.val
      (dataSize wide) l.lanes l.bits m.val n.val high.toNat
  | .zip => execute_aarch64_instrs_vector_transfer_vector_permute_zip d.val
      (dataSize wide) l.bits m.val n.val l.pairs high.toNat

end IsaWitness.Std.Forms.VectorPermute
