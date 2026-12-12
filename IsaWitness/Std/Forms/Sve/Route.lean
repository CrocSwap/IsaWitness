/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.FixedBits

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode
namespace IsaWitness.Std.Forms.Sve
set_option autoImplicit false

/-- All SVE forms take the same major opcode arm, independently of bit 31. -/
public theorem route (real : Type) [SailReal real] (pc : Int) (w : BitVec 32)
    (h : w.extractLsb' 25 4 = 2#4) :
    (__DecodeA64 pc w : SailM Unit) = __DecodeA64_SVE pc w := by
  have tag : Sail.BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb w 28 25) = 2#4 := h
  rw [ArmFull.Functions.__DecodeA64]
  simp only [tag, BitVec.reduceBEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

end IsaWitness.Std.Forms.Sve
