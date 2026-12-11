/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Effects

@[expose] public section

/-! Scalar FP encodings and interpretation of the model's rounding and alternate-FP controls. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

def Format.exponentBits : Format → Nat
  | .half => 5
  | .single => 8
  | .double => 11

def Format.fractionBits (f : Format) : Nat := f.bits - f.exponentBits - 1

def pack (f : Format) (sign : BitVec 1) (exp : BitVec f.exponentBits)
    (fraction : BitVec f.fractionBits) : BitVec f.bits :=
  Sail.BitVec.castWidth ((sign +++ exp) +++ fraction)

def zero (f : Format) (sign : BitVec 1) : BitVec f.bits := pack f sign 0 0

def infinity (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (BitVec.allOnes _) 0

def maxNormal (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (Sail.BitVec.castWidth (BitVec.allOnes (f.exponentBits - 1) +++ 0#1))
    (BitVec.allOnes _)

def rounding (fpcr : BitVec 64) : FPRounding :=
  match (_get_FPCRType_RMode fpcr).toNat with
  | 0 => .FPRounding_TIEEVEN
  | 1 => .FPRounding_POSINF
  | 2 => .FPRounding_NEGINF
  | _ => .FPRounding_ZERO

def nanBits (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (BitVec.allOnes _)
    (Sail.BitVec.castWidth (1#1 +++ (0 : BitVec (f.fractionBits - 1))))

noncomputable def defaultNaN (f : Format) (fpcr : BitVec 64) : Effects (BitVec f.bits) := do
  let alt ← Effects.alternateFP
  pure (nanBits f (if alt then _get_FPCRType_AH fpcr else 0#1))

end IsaWitness.Std.Forms.ScalarFP
