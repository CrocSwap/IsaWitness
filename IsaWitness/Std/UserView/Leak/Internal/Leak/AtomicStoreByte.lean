/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.FaultFrame
public import IsaWitness.Std.Arch.Memory.Internal.AtomicCalls
public import IsaWitness.Std.Arch.Memory.Internal.StorePair
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

theorem storeBytes_get_inside {n : Nat} (M : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (v : BitVec (8 * n)) (i : Nat) (hi : i < n) :
    (storeBytes M pa v).get? (pa + i) = some (v.extractLsb' (8 * i) 8) := by
  rw [Std.ExtHashMap.get?_eq_getElem?, storeBytes_eq_range]
  suffices ∀ k, i < k →
      ((List.range k).foldl (fun m j => m.insert (pa + j) (v.extractLsb' (8 * j) 8)) M)[pa + i]? =
        some (v.extractLsb' (8 * i) 8) from this n hi
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lt
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : k = i
    · subst k; simp
    · simpa [Std.ExtHashMap.getElem?_insert, h] using ih (by omega)


end
end IsaWitness.Std.Leak

