/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.FaultCutCompose
import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ByteWrites
public import IsaWitness.ModelIface.Step.Export.UserDataCut
public import IsaWitness.ModelIface.Step.Export.UserDataTrace

/-! # User L2 (A25) Little-endian images of committed byte prefixes. -/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.ByteLog
namespace IsaWitness.Release.Export.UserCut
set_option autoImplicit false

variable {m j : Nat} {s t : State} {L : List (Bool × BitVec 64 × Nat)}
  {k n : Nat} {W : List (BitVec 64 × BitVec 8)}

theorem lastWrite_bytes (a : BitVec 64) (v : BitVec m) (n : Nat)
    (fit : a.toNat + n ≤ 2 ^ 64) (q : BitVec 64) :
    lastWrite (byteWrites a v n) q =
      if a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n then
        some (v.extractLsb' (8 * (q.toNat - a.toNat)) 8)
      else none := by
  induction n with
  | zero => simp [byteWrites, lastWrite]
  | succ n ih =>
    have addr : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ByteWrites.byteWrites_succ, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.FaultCutCompose.lastWrite_split, ih (by omega)]
    by_cases h : a + BitVec.ofNat 64 n = q
    · have eq : q.toNat = a.toNat + n := h ▸ addr
      have inside : a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + (n + 1) := by omega
      rw [ite_eq_left inside, show q.toNat - a.toNat = n by omega]
      simp [lastWrite, h]
    · have ne : q.toNat ≠ a.toNat + n := by
        intro he
        exact h (BitVec.eq_of_toNat_eq (addr.trans he.symm))
      have iff : (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + (n + 1)) ↔
          (a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n) := by omega
      simp only [iff]
      simp [lastWrite, h]

private theorem prefix_bytes {a : BitVec 64} {v : BitVec m}
    (hp : W <+: byteWrites a v n) :
    W.length ≤ n ∧ W = byteWrites a v W.length := by
  have len := hp.length_le
  simp only [byteWrites, List.length_map, List.length_range] at len
  refine ⟨len, ?_⟩
  have take : (byteWrites a v n).take W.length = W := by
    obtain ⟨tail, eq⟩ := hp
    rw [← eq, List.take_left]
  simpa only [byteWrites, ← List.map_take, List.take_range, Nat.min_eq_left len] using take.symm

theorem rangeValueImage {a : BitVec 64} {v : BitVec m}
    (cut : MemFaultCutV3 s t L k W) (hp : W <+: byteWrites a v n)
    (fit : a.toNat + n ≤ 2 ^ 64) (q : BitVec 64) (lo : q.toNat < 2 ^ 55)
    (b : BitVec 8) (hb : el0ReadByte? t q = some b) :
    if a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + W.length then
      v.extractLsb' (8 * (q.toNat - a.toNat)) 8 = b
    else el0ReadByte? s q = some b := by
  obtain ⟨len, eq⟩ := prefix_bytes hp
  have frame := cut.1.frame q lo b hb
  rw [eq, lastWrite_bytes _ _ _ (by omega)] at frame
  split <;> rename_i h <;> simpa only [h, and_self, ↓reduceIte] using frame

/-- Two consecutive ranges may have different widths and different packed source values.
The second range starts at the end of the first, even if the cut interrupts the first. -/
theorem pairRangeImage {a c : BitVec 64} {v : BitVec m} {w : BitVec j} {r : Nat}
    (cut : MemFaultCutV3 s t L k W)
    (hp : W <+: byteWrites a v n ++ byteWrites c w r)
    (next : c.toNat = a.toNat + n) (fit : c.toNat + r ≤ 2 ^ 64)
    (q : BitVec 64) (lo : q.toNat < 2 ^ 55) (b : BitVec 8)
    (hb : el0ReadByte? t q = some b) :
    if a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + W.length then
      if q.toNat < c.toNat then v.extractLsb' (8 * (q.toNat - a.toNat)) 8 = b
      else w.extractLsb' (8 * (q.toNat - c.toNat)) 8 = b
    else el0ReadByte? s q = some b := by
  have len := hp.length_le
  simp only [List.length_append, byteWrites, List.length_map, List.length_range] at len
  have eq : W = byteWrites a v (min W.length n) ++ byteWrites c w (W.length - n) := by
    have take : (byteWrites a v n ++ byteWrites c w r).take W.length = W := by
      obtain ⟨tail, eq⟩ := hp
      rw [← eq, List.take_left]
    rw [List.take_append] at take
    simpa only [byteWrites, ← List.map_take, List.take_range, List.length_map,
      List.length_range, Nat.min_eq_left (show W.length - n ≤ r by omega)] using take.symm
  have frame := cut.1.frame q lo b hb
  rw [eq, IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.FaultCutCompose.lastWrite_split, lastWrite_bytes _ _ _ (by omega),
    lastWrite_bytes _ _ _ (by omega)] at frame
  by_cases before : q.toNat < c.toNat
  · have out : ¬ (c.toNat ≤ q.toNat ∧ q.toNat < c.toNat + (W.length - n)) := by omega
    rw [ite_eq_right out] at frame
    rw [ite_eq_left before]
    split
    · rw [ite_eq_left (by omega)] at frame
      exact frame
    · rw [ite_eq_right (by omega)] at frame
      exact frame
  · rw [ite_eq_right before]
    split
    · rw [ite_eq_left (by omega)] at frame
      exact frame
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at frame
      exact frame

end IsaWitness.Release.Export.UserCut
