/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatStoreIndex
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CutUniqueV3

/-! # D369/A46: the bytes of contiguous store ranges do not repeat

`storeRanges start ns` performs byte `i` at `start + i` (`storeRanges_index`). Under `start + ns.sum ≤ 2^64` these
addresses are distinct, so the flat bytes and `accBytes` are nonrepeating (`storeRanges_nodup`,
`accBytes_storeRanges_nodup`); chunk widths are arbitrary, zeros included. Hence the cut point of a store-range
access is unique at fixed endpoints (`storeRanges_cut_unique`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem storeRanges_nodup (start : Nat) (ns : List Nat) (fit : start + ns.sum ≤ 2 ^ 64) :
    (flatAccessBytes (storeRanges start ns)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij h
  have hl := storeRanges_length start ns
  have ei := (List.getElem?_eq_getElem hi).symm.trans (storeRanges_index start ns i (by omega))
  have ej := (List.getElem?_eq_getElem hj).symm.trans (storeRanges_index start ns j (by omega))
  rw [h] at ei
  have e := Option.some.inj (ei.symm.trans ej)
  have h2 := congrArg (fun x : Bool × BitVec 64 => x.2.toNat) e
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  omega

theorem accBytes_storeRanges_nodup (start : Nat) (ns : List Nat) (fit : start + ns.sum ≤ 2 ^ 64) :
    (accBytes (storeRanges start ns)).Nodup := by
  rw [accBytes_flat]
  have inj : Function.Injective (fun b : Bool × BitVec 64 => (b.1, some b.2.toNat)) := by
    intro a b h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 (BitVec.eq_of_toNat_eq h.2)
  unfold List.Nodup
  exact List.Pairwise.map _ (fun a b hab e => hab (inj e)) (storeRanges_nodup start ns fit)

/-- The cut point of a store-range access is unique at fixed endpoints (V3). -/
theorem storeRanges_cut_unique {s t : State} {start : Nat} {ns : List Nat} {n m : Nat}
    {W V : List (BitVec 64 × BitVec 8)} (fit : start + ns.sum ≤ 2 ^ 64)
    (h1 : MemFaultCutV3 s t (storeRanges start ns) n W) (h2 : MemFaultCutV3 s t (storeRanges start ns) m V) :
    n = m :=
  h1.cut_unique (accBytes_storeRanges_nodup start ns fit) h2

end
end IsaWitness.Std.Leak
