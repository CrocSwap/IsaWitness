/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutBytes
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatWrite
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1RRel2

/-! # The memory fault cut: completed stores (D369)

A successful plain store is a completed cut: all `n` bytes of `w` were written at `va, va + 1, …` in order and nothing
else visible changed. The memory part is `Flat/FlatWrite.write_flat`. The event part is a premise
(`memWrite_doneCut_of_events`) that any source can supply; `memWrite_doneCut` supplies it from
`Rel2.memCallV1R_bytes` under `Rel2.RelWB s` (the old `RelWB` is unsatisfiable, decision 278). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

/-- **Completed store, events given**: the run's data bytes are the store's `n` bytes. -/
theorem memWrite_doneCut_of_events {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n false false)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·))) (hdis : DescDisjoint s)
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.write va n acc w).run s = .ok () t)
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(true, va, n)]) :
    MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  have hlen : (accBytes [(true, va, n)]).length = n := by simp [accBytes]
  obtain ⟨inside, outside⟩ := FlatWrite.write_flat hW hinj hdis (.inr (.inr ⟨rfl, rfl, hrun⟩))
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

/-- **Completed store** under `Rel2.RelWB s` (events from `Rel2.memCallV1R_bytes`). -/
theorem memWrite_doneCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {w : BitVec (n * 8)} (hc : Rel2.MemV1R (Mem.Call.write va n acc w)) (hrel : Rel2.RelWB s)
    (hW : WriteReady s va acc n false false)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·))) (hdis : DescDisjoint s)
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.write va n acc w).run s = .ok () t) :
    MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) :=
  memWrite_doneCut_of_events hW hinj hdis low hrun (Rel2.memCallV1R_bytes _ hc s hrel () t hrun)

end

end IsaWitness.Std.Leak
