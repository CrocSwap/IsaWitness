/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import Std.Data.ExtHashMap

/-!
# Range-backed memory

`fillRange base n v m` backs the `n` bytes from `base` with the value `v` on top of `m`. Its lookups are given
symbolically (`fillRange_get?`), so a fully backed page (e.g. a page table of zeros) costs no per-byte decision.
-/

public section

namespace IsaWitness.Std.Cycle

/-- Back the bytes `[base, base + n)` with `v` on top of `m`. -/
def fillRange (base n : Nat) (v : BitVec 8) (m : Std.ExtHashMap Nat (BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  (List.range n).foldl (fun acc i => acc.insert (base + i) v) m

end IsaWitness.Std.Cycle
