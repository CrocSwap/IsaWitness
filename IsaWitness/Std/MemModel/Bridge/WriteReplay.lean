/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull

public section
namespace IsaWitness.Std.MemModel.Bridge
open Sail Sail.ConcurrencyInterfaceV1
set_option autoImplicit false

/-- The byte updates of one write, in `writeBytes` order. -/
@[expose] def writeList (addr n : Nat) (v : BitVec (8 * n)) : List (Nat × BitVec 8) :=
  List.ofFn (fun i : Fin n => (addr + i.val, v.extractLsb' (8 * i.val) 8))

/-- The memory after one event: a `memWrite` with a value stores its bytes; every other event
leaves memory unchanged. -/
@[expose] def applyEvent (m : Std.ExtHashMap Nat (BitVec 8)) : Event → Std.ExtHashMap Nat (BitVec 8)
  | .memWrite pa size _ _ (some v) _ => (writeList pa size v).foldl (fun m p => m.insert p.1 p.2) m
  | _ => m

/-- Replay the writes of an event sequence. -/
@[expose] def replayWrites (es : List Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  es.foldl applyEvent m

end IsaWitness.Std.MemModel.Bridge
