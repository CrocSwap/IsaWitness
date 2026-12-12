/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.ByteStore

/-! # The memory fault cut: ordered byte prefix with committed writes (D369)

A store crossing a 16-byte quantity goes byte by byte, low byte first. If it aborts at byte `k`, the first `k` bytes
were written in order and nothing else changed: `MemAbortCut s z [(true, va, n)] k (byteWrites va v k)`. This wraps
`Fault/ByteStore.byte_store_frame`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Leak
set_option autoImplicit false

@[expose] public section

/-- The first `k` bytes of `v` written at `va, va + 1, …`, in order. -/
def byteWrites {m : Nat} (va : BitVec 64) (v : BitVec m) (k : Nat) : List (BitVec 64 × BitVec 8) :=
  (List.range k).map fun i => (va + BitVec.ofNat 64 i, v.extractLsb' (8 * i) 8)

end

public section

theorem byteWrites_succ {m : Nat} (va : BitVec 64) (v : BitVec m) (k : Nat) :
    byteWrites va v (k + 1) = byteWrites va v k ++ [(va + BitVec.ofNat 64 k, v.extractLsb' (8 * k) 8)] := by
  simp [byteWrites, List.range_succ]

theorem add_ofNat_eq_iff {va q : BitVec 64} {i : Nat} (h : va.toNat + i < 2 ^ 64) :
    (va + BitVec.ofNat 64 i = q) ↔ q.toNat = va.toNat + i := by
  constructor
  · rintro rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt h]
  · intro hq
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hq, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt h]

theorem lastWrite_byteWrites {m : Nat} (va : BitVec 64) (v : BitVec m) (q : BitVec 64) :
    ∀ k, va.toNat + k ≤ 2 ^ 64 →
      lastWrite (byteWrites va v k) q =
        if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then some (v.extractLsb' (8 * (q.toNat - va.toNat)) 8)
        else none
  | 0, _ => by
    simp only [byteWrites, List.range_zero, List.map_nil, lastWrite, List.reverse_nil, List.find?_nil,
      Option.map_none]
    rw [if_neg (by omega)]
  | k + 1, hk => by
    have ih := lastWrite_byteWrites va v q k (by omega)
    unfold lastWrite at ih ⊢
    rw [byteWrites_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    by_cases e : q.toNat = va.toNat + k
    · have he : (va + BitVec.ofNat 64 k == q) = true := by
        simp only [beq_iff_eq]; exact (add_ofNat_eq_iff (by omega)).mpr e
      simp only [he, Option.map_some]
      rw [if_pos (by omega)]
      congr 2; omega
    · have he : (va + BitVec.ofNat 64 k == q) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => e ((add_ofNat_eq_iff (by omega)).mp h)
      simp only [he]
      rw [ih]
      by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k
      · rw [if_pos r, if_pos (by omega)]
      · rw [if_neg r, if_neg (by omega)]

theorem accBytes_single_take (w : Bool) (va : BitVec 64) {k n : Nat} (hk : k ≤ n) :
    (accBytes [(w, va, n)]).take k = accBytes [(w, va, k)] := by
  simp [accBytes, ← List.map_take, List.take_range, Nat.min_eq_left hk]

theorem writeVAs_accBytes_write (va : BitVec 64) (k : Nat) :
    writeVAs (accBytes [(true, va, k)]) = (List.range k).map fun i => some (va + BitVec.ofNat 64 i).toNat := by
  simp [writeVAs, accBytes, List.filterMap_map, Function.comp_def]

/-- **Ordered byte-prefix abort**: a quantity-crossing store aborted after its first `k` bytes; those bytes were
written in order (`byteWrites va v k`) and nothing else visible changed. -/
theorem memBytes_store_abortCut {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : DescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (R : State → Prop) (init : R s)
    (same : ∀ t u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → R t → R u)
    (one : ∀ (x : BitVec 64) (flag : Bool) (val : BitVec 8) (t u : State), R t →
      AArch64_MemSingle_set__1 x 1 acc flag false val t = .ok () u →
      R u ∧ EventsPrefix t u ∧ dataVATraceV2 (eventDelta t u) = [(some x.toNat, 1, true)])
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    ∃ k < n, MemAbortCut s z [(true, va, n)] k (byteWrites va v k) := by
  obtain ⟨pre, k, hk, hb, fr⟩ := byte_store_frame back inv scope host store memory noHalves v width pair misaligned
    crosses little sep low inj R init same one ab
  refine ⟨k, hk, ⟨pre, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [accBytes]; omega
  · intro b; rw [accBytes_single_take _ _ (Nat.le_of_lt hk)]; exact hb b
  · rw [accBytes_single_take _ _ (Nat.le_of_lt hk), writeVAs_accBytes_write]
    simp [byteWrites]
  · intro q hq b hz
    have h := fr q hq b hz
    rw [lastWrite_byteWrites va v q k (by omega)]
    by_cases r : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k
    · rw [if_pos r] at h ⊢; exact h
    · rw [if_neg r] at h ⊢; exact h
  · simp [accBytes]; exact hk

end

end IsaWitness.Std.Leak
