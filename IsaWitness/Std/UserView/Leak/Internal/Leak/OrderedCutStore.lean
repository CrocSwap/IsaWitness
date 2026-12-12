/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutResult
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutBytes

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

theorem byteWrites_prefix {m : Nat} (va : BitVec 64) (v : BitVec m) {k n : Nat}
    (h : k ≤ n) : byteWrites va v k <+: byteWrites va v n := by
  induction h with
  | refl => exact ⟨[], List.append_nil _⟩
  | step _ ih =>
    obtain ⟨xs, hx⟩ := ih
    rw [byteWrites_succ, ← hx]
    exact ⟨_, (List.append_assoc _ _ _).symm⟩

/-- A flat store's little-endian byte equation suffices at every cut. -/
theorem byteWrites_agree {n : Nat} {va : BitVec 64} {v : BitVec (n * 8)}
    {new : BitVec 64 → BitVec 8}
    (store : ∀ i, i < n → new (va + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8)
    {k : Nat} (h : k ≤ n) {q b}
    (hw : (q, b) ∈ byteWrites va (v.cast (Nat.mul_comm n 8)) k) :
    new q = b := by
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hw
  cases he
  rw [store i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) h)]
  rfl

end
end IsaWitness.Std.Leak

