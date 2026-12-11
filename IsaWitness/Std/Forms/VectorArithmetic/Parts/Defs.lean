/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.Forms.VectorLogical
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic.Parts

@[expose] def read (high : Bool) (n : Fin 32) (r : Regs) : BitVec 64 :=
  if high then VectorHalves.hi (readV n 128 r) else readV n 64 r

@[expose] def write (high : Bool) (d : Fin 32) (value : BitVec 64) (r : Regs) : BitVec (dataSize high) :=
  match high with
  | false => value
  | true => value +++ readV d 64 r

end IsaWitness.Std.Forms.VectorArithmetic.Parts
