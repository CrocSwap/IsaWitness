/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall

public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicWriteLog
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.AtomicFailDoneCut

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

private theorem add_ofNat_eq_iff {va q : BitVec 64} {i : Nat} (h : va.toNat + i < 2 ^ 64) :
    (va + BitVec.ofNat 64 i = q) ↔ q.toNat = va.toNat + i := by
  constructor
  · rintro rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt h]
  · intro hq
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hq, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt h]

theorem lastWrite_byteWrites {m : Nat} (va : BitVec 64) (v : BitVec m) (q : BitVec 64) :
    ∀ k, va.toNat + k ≤ 2 ^ 64 →
      lastWrite (byteWrites va v k) q =
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
          some (v.extractLsb' (8 * (q.toNat - va.toNat)) 8)
        else none
  | 0, _ => by
    simp only [byteWrites, List.range_zero, List.map_nil, lastWrite, List.reverse_nil,
      List.find?_nil,
      Option.map_none]
    rw [ite_eq_right (by omega)]
  | k + 1, hk => by
    have ih := lastWrite_byteWrites va v q k (by omega)
    unfold lastWrite at ih ⊢
    rw [byteWrites_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.find?_cons]
    by_cases e : q.toNat = va.toNat + k
    · have he : (va + BitVec.ofNat 64 k == q) = true := by
        simp only [beq_iff_eq]; exact (add_ofNat_eq_iff (by omega)).mpr e
      simp only [he, Option.map_some]
      rw [ite_eq_left (by omega)]
      congr 2; omega
    · have he : (va + BitVec.ofNat 64 k == q) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => e ((add_ofNat_eq_iff (by omega)).mp
          h)
      simp only [he]
      rw [ih]
      by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k
      · rw [ite_eq_left r, ite_eq_left (by omega)]
      · rw [ite_eq_right r, ite_eq_right (by omega)]


theorem atomic_write_done {s t : State} {va : BitVec 64} {n : Nat} {v : BitVec (8 * n)}
    (low : va.toNat + n ≤ 2 ^ 55) (pref : EventsPrefix s t)
    (eq : runBytesV3 s t = runBytes s t)
    (bytes : ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n), (true, va, n)])
    (frame : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b, el0ReadByte? t q = some b →
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
        v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b
      else el0ReadByte? s q = some b) :
    let L := [(false, va, n), (true, va, n)]
    MemFaultCutV3 s t L (accBytes L).length (byteWrites va v n) := by
  intro L
  refine ⟨⟨pref, Nat.le_refl _, ?_, ?_, ?_⟩, ?_⟩
  · intro b; rw [List.take_length, ← eq]; exact bytes b
  · rw [List.take_length]
    simp [L, byteWrites, writeVAs, accBytes, Function.comp_def, List.filterMap_map]
  · intro q hq b seen
    rw [lastWrite_byteWrites va v q n (by omega)]
    have f := frame q hq b seen
    split at f <;> rename_i r <;> simp only [r, ↓reduceIte] <;> exact f
  · intro b; rw [List.take_length]; exact bytes b

end TypedMem
end IsaWitness.Std.Leak
