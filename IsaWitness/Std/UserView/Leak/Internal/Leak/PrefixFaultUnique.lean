/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CutComposeV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CutUniqueV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultEmptyPrefix

/-! # D369/A25: a full prefix then an empty V3 fault, and the unique cut point

A completed V3 cut over `L` from `s` to `t`, followed by a zero-length V3 fault cut over `K` from `t` to `z`, is
a V3 cut over `L ++ K` from `s` to `z` at exactly `(accBytes L).length`, with the prefix's writes
(`MemFaultCutV3.prefix_fault`). It is a strict abort when `K` has a byte (`prefix_fault_strict`). When the bytes
of `L ++ K` are distinct, every V3 cut at those endpoints has that size and the same write addresses
(`prefix_fault_unique`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

variable {s t z : State} {L K : List (Bool × BitVec 64 × Nat)} {W V : List (BitVec 64 × BitVec 8)}

theorem MemFaultCutV3.prefix_fault (h : MemFaultCutV3 s t L (accBytes L).length W)
    (g : MemFaultCutV3 t z K 0 V) : MemFaultCutV3 s z (L ++ K) (accBytes L).length W := by
  have c := h.after_done g
  rw [g.1.zero_writes, List.append_nil, Nat.add_zero] at c
  exact c

theorem MemFaultCutV3.prefix_fault_strict (hK : accBytes K ≠ []) :
    (accBytes L).length < (accBytes (L ++ K)).length := by
  rw [accBytes_split, List.length_append]
  have : 0 < (accBytes K).length := List.length_pos_iff.mpr hK
  omega

/-- **Unique cut point**: with distinct bytes, every V3 cut from `s` to `z` over `L ++ K` stops after exactly
the prefix, with the prefix's write addresses. -/
theorem MemFaultCutV3.prefix_fault_unique (nd : (accBytes (L ++ K)).Nodup)
    (h : MemFaultCutV3 s t L (accBytes L).length W) (g : MemFaultCutV3 t z K 0 V)
    {m : Nat} {U : List (BitVec 64 × BitVec 8)} (c : MemFaultCutV3 s z (L ++ K) m U) :
    m = (accBytes L).length ∧ U.map (fun w => some w.1.toNat) = W.map (fun w => some w.1.toNat) := by
  have p := h.prefix_fault g
  exact ⟨c.cut_unique nd p, c.writes_unique nd p⟩

end
end IsaWitness.Std.Leak
