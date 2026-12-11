/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalEstimate.Defs

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute

namespace IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
open IntegerReciprocalEstimate
set_option autoImplicit false
set_option maxRecDepth 1024

def seedSite (sqrt : Bool) : Nat := if sqrt then 5026 else 5024
def firstLaneSite (sqrt : Bool) : Nat := if sqrt then 5027 else 5025

noncomputable def model {real : Type} [SailReal real] (sqrt wide : Bool)
    (d n : Fin 32) : SailM Unit :=
  if sqrt then execute_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int
    (real := real) d.val (dataSize wide) (DotProduct.lanes wide : Int) n.val
  else execute_aarch64_instrs_vector_arithmetic_unary_special_recip_int
    (real := real) d.val (dataSize wide) (DotProduct.lanes wide : Int) n.val

end IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalVector
