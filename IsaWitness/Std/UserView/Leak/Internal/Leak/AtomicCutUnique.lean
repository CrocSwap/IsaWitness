/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CutUniqueV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem

/-! # D369/A46: a successful CAS has nonrepeating access bytes, so a unique cut

One access of at most `2^64` bytes has distinct byte addresses (`accBytes_single_nodup`). A read of the operand
followed by a write of it differs at least in the kind (`accBytes_readWrite_nodup`). A successful atomic's accesses
(`memAccsR` with the comparison passing) are exactly that read and write (`atomic_success_accs`). Its bytes do not
repeat (`atomic_success_nodup`), and so by `CutUniqueV3` its V3 cut point is unique at fixed endpoints
(`atomic_success_cut_unique`). A failing comparison leaves just the read (`atomic_fail_nodup`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem accBytes_single_nodup (w : Bool) (va : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) :
    (accBytes [(w, va, n)]).Nodup := by
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  unfold List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j hi hj hij e
  simp only [List.mem_range] at hi hj
  simp only [Prod.mk.injEq, Option.some.injEq, true_and] at e
  have e1 : va + BitVec.ofNat 64 i = va + BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq e
  have e2 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have e3 := congrArg BitVec.toNat e2
  simp only [BitVec.toNat_ofNat] at e3
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e3
  omega

theorem accBytes_readWrite_nodup (va : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 64) :
    (accBytes [(false, va, n), (true, va, n)]).Nodup := by
  rw [show [(false, va, n), (true, va, n)] = [(false, va, n)] ++ [(true, va, n)] from rfl, accBytes_split]
  unfold List.Nodup
  rw [List.pairwise_append]
  refine ⟨accBytes_single_nodup false va n hn, accBytes_single_nodup true va n hn, ?_⟩
  intro a ha b hb e
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at ha hb
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  simp at e

theorem atomic_success_accs {k : Nat} (va : BitVec 64) (cmp o : BitVec k) (acc : AccessDescriptor)
    (v : BitVec k) (pass : atomicCmpFail acc.modop cmp v = false) :
    memAccsR (Mem.Call.atomic va cmp o acc) v = [(false, va, k / 8), (true, va, k / 8)] := by
  simp [memAccsR, pass]

/-- **A successful atomic's accesses do not repeat a byte.** -/
theorem atomic_success_nodup {k : Nat} (va : BitVec 64) (cmp o : BitVec k) (acc : AccessDescriptor)
    (v : BitVec k) (pass : atomicCmpFail acc.modop cmp v = false) (hk : k / 8 ≤ 2 ^ 64) :
    (accBytes (memAccsR (Mem.Call.atomic va cmp o acc) v)).Nodup := by
  rw [atomic_success_accs va cmp o acc v pass]
  exact accBytes_readWrite_nodup va (k / 8) hk

theorem atomic_fail_nodup {k : Nat} (va : BitVec 64) (cmp o : BitVec k) (acc : AccessDescriptor)
    (v : BitVec k) (fail : atomicCmpFail acc.modop cmp v = true) (hk : k / 8 ≤ 2 ^ 64) :
    (accBytes (memAccsR (Mem.Call.atomic va cmp o acc) v)).Nodup := by
  have : memAccsR (Mem.Call.atomic va cmp o acc) v = [(false, va, k / 8)] := by simp [memAccsR, fail]
  rw [this]
  exact accBytes_single_nodup false va (k / 8) hk

/-- **Unique cut size of a successful atomic** at fixed endpoints (V3). -/
theorem atomic_success_cut_unique {k : Nat} {va : BitVec 64} {cmp o : BitVec k} {acc : AccessDescriptor}
    {v : BitVec k} {s t : State} {n m : Nat} {W V : List (BitVec 64 × BitVec 8)}
    (pass : atomicCmpFail acc.modop cmp v = false) (hk : k / 8 ≤ 2 ^ 64)
    (h1 : MemFaultCutV3 s t (memAccsR (Mem.Call.atomic va cmp o acc) v) n W)
    (h2 : MemFaultCutV3 s t (memAccsR (Mem.Call.atomic va cmp o acc) v) m V) : n = m :=
  h1.cut_unique (atomic_success_nodup va cmp o acc v pass hk) h2

end
end IsaWitness.Std.Leak
