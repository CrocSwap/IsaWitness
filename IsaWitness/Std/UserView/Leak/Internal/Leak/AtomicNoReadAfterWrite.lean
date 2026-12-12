/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatAccessDisjoint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem

/-! # D369/A46: a successful CAS reads no byte after writing it

A successful atomic's access log is `[(false, va, n), (true, va, n)]` (n = k/8): a read of the operand, then a
write of the same bytes. So the strong condition "no read of any written byte" (`FlatAccessDisjoint`) fails as soon
as `n > 0` (`cas_reads_written`). The correct order condition holds: in flat byte order, no byte is read after it
was written (`cas_noReadAfterWrite`), since every read precedes every write. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

/-- No byte is read after it was written, in flat byte order. -/
theorem readWrite_noReadAfterWrite (va : BitVec 64) (n : Nat) :
    (flatAccessBytes [(false, va, n), (true, va, n)]).Pairwise
      (fun a b => a.1 = true → b.1 = false → a.2 ≠ b.2) := by
  rw [show [(false, va, n), (true, va, n)] = [(false, va, n)] ++ [(true, va, n)] from rfl,
    flatAccessBytes_append, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro a _ ha _ _ hw
    obtain ⟨_, ea⟩ := flatAccessBytes_kind ha
    simp [flatAccessBytes] at ha
    obtain ⟨i, _, rfl⟩ := ha
    cases hw
  · refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro _ b _ hb _ _ hr
    simp [flatAccessBytes] at hb
    obtain ⟨j, _, rfl⟩ := hb
    cases hr
  · intro a ha _ _ hw
    simp [flatAccessBytes] at ha
    obtain ⟨i, _, rfl⟩ := ha
    cases hw

/-- **A successful atomic reads no byte after writing it.** -/
theorem cas_noReadAfterWrite {k : Nat} (va : BitVec 64) (cmp o : BitVec k) (acc : AccessDescriptor)
    (v : BitVec k) (pass : atomicCmpFail acc.modop cmp v = false) :
    (flatAccessBytes (memAccsR (Mem.Call.atomic va cmp o acc) v)).Pairwise
      (fun a b => a.1 = true → b.1 = false → a.2 ≠ b.2) := by
  have : memAccsR (Mem.Call.atomic va cmp o acc) v = [(false, va, k / 8), (true, va, k / 8)] := by
    simp [memAccsR, pass]
  rw [this]
  exact readWrite_noReadAfterWrite va (k / 8)

/-- The strong condition fails: a successful atomic of positive width reads a byte it writes. -/
theorem cas_reads_written {k : Nat} (va : BitVec 64) (cmp o : BitVec k) (acc : AccessDescriptor)
    (v : BitVec k) (pass : atomicCmpFail acc.modop cmp v = false) (pos : 0 < k / 8) :
    (true, va) ∈ flatAccessBytes (memAccsR (Mem.Call.atomic va cmp o acc) v) ∧
      (false, va) ∈ flatAccessBytes (memAccsR (Mem.Call.atomic va cmp o acc) v) := by
  have : memAccsR (Mem.Call.atomic va cmp o acc) v = [(false, va, k / 8), (true, va, k / 8)] := by
    simp [memAccsR, pass]
  rw [this]
  refine ⟨?_, ?_⟩
  · simp only [flatAccessBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      List.mem_map, List.mem_range]
    exact .inr ⟨0, pos, by simp⟩
  · simp only [flatAccessBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
      List.mem_map, List.mem_range]
    exact .inl ⟨0, pos, by simp⟩

end
end IsaWitness.Std.Leak
