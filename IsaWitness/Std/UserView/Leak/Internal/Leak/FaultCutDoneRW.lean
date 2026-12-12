/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDone
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatRead

/-! # The memory fault cut: completed pair stores and reads (D369)

- `memStore_doneCut_of_events`: every successful plain store form `write_flat` covers (`write`, `writeP`, and
  `writePO` with the low half first) is a completed cut.
- `memRead_doneCut_of_events`: a successful read or pair read is a completed cut with no writes, and the value
  returned is the bytes readable at `s` (value provenance).
The event agreement is a premise; `Rel2.memCallV1R_bytes` supplies it under `Rel2.RelWB s`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

/-- **Completed store, any plain form**, events given. -/
theorem memStore_doneCut_of_events {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·))) (hdis : DescDisjoint s)
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(true, va, n)]) :
    MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  obtain ⟨inside, outside⟩ := FlatWrite.write_flat hW hinj hdis hrun
  refine ⟨ev.1, Nat.le_refl _, ?_, ?_, ?_⟩
  · intro b; rw [List.take_length]; exact ev.2 b
  · rw [List.take_length, writeVAs_accBytes_write]; simp [byteWrites]
  · intro q hq b hz
    rw [lastWrite_byteWrites va _ q n (by omega)]
    by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n
    · rw [if_pos r]
      have hq' : va + BitVec.ofNat 64 (q.toNat - va.toNat) = q :=
        (add_ofNat_eq_iff (by omega)).mpr (by omega)
      have h := inside (q.toNat - va.toNat) (by omega)
      rw [hq', hz] at h
      exact (Option.some.inj h).symm
    · rw [if_neg r]
      have bit : q.getLsbD 55 = false := by
        rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
      have away : ∀ x ∈ (List.range n).map (va.toNat + ·), q.toNat % 2 ^ 56 ≠ x % 2 ^ 56 := by
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [← outside q bit away]; exact hz

theorem writeVAs_accBytes_read (va : BitVec 64) (k : Nat) : writeVAs (accBytes [(false, va, k)]) = [] := by
  simp [writeVAs, accBytes, List.filterMap_map, Function.comp_def]

/-- **Completed read**, events given: no writes, the EL0 view is unchanged, and the value is the bytes readable at
`s`. -/
theorem memRead_doneCut_of_events {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(false, va, n)]) :
    MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨vals, same⟩ := FlatRead.read_flat hR hdis hrun
  refine ⟨⟨ev.1, Nat.le_refl _, ?_, ?_, ?_⟩, vals⟩
  · intro b; rw [List.take_length]; exact ev.2 b
  · rw [List.take_length, writeVAs_accBytes_read]; rfl
  · intro q hq b hz
    simp only [lastWrite, List.reverse_nil, List.find?_nil, Option.map_none]
    have bit : q.getLsbD 55 = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
    rw [← same q bit]; exact hz

end

end IsaWitness.Std.Leak
