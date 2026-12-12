/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.PredicateCount.Defs

namespace IsaWitness.Std.Forms.Sve.Cntb

/-- Count for the implemented power-of-two vector lengths. Byte, halfword
and word elements can exceed the existing doubleword count's 32 lanes. -/
@[expose] public def elements (n : Int) (pattern : BitVec 5) : Int :=
  match pattern.toNat with
  | 11 => if n ≥ 64 then 64 else 0
  | 12 => if n ≥ 128 then 128 else 0
  | 13 => if n ≥ 256 then 256 else 0
  | _ => SveCount.elementsFor n pattern

end IsaWitness.Std.Forms.Sve.Cntb
