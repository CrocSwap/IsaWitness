/- SPDX-License-Identifier: Apache-2.0 -/
module
/-! Little-endian byte writes in execution order. The newest write wins. -/
@[expose] public section
namespace IsaWitness.Std.ByteLog
set_option autoImplicit false

def byteWrites {m : Nat} (va : BitVec 64) (v : BitVec m) (n : Nat) :
    List (BitVec 64 × BitVec 8) :=
  (List.range n).map fun i => (va + BitVec.ofNat 64 i, v.extractLsb' (8 * i) 8)

def lastWrite (writes : List (BitVec 64 × BitVec 8)) (q : BitVec 64) : Option (BitVec 8) :=
  (writes.reverse.find? fun p => p.1 == q).map Prod.snd

end IsaWitness.Std.ByteLog
