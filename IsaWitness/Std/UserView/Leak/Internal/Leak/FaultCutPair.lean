/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutBytes
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SplitFrame
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SimdStore

/-! # The memory fault cut: split pair and SIMD halves (D369)

A pair store crossing a 16-byte quantity, and a 16-byte SIMD store aligned only to 8, go as two halves, low half
first. If one aborts, either nothing or exactly the low half was written:
`MemAbortCut s z [(true, va, n)] k (byteWrites va v k)` with `k = 0 ∨ k = half`. These wrap
`Fault/SplitFrame.split_store_frame` and `Fault/SimdStore.simd_store_frame`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

/-- The byte-prefix frame shape of the `Fault/*` lemmas is an abort cut with the committed bytes of `v`. -/
theorem abortCut_of_bytePrefix {s z : State} {va : BitVec 64} {n k : Nat} {m : Nat} {v : BitVec m}
    (low : va.toNat + n ≤ 2 ^ 55) (hk : k < n) (pre : EventsPrefix s z)
    (hb : ∀ b, b ∈ runBytes s z ↔ b ∈ accBytes [(true, va, k)])
    (fr : ∀ q : BitVec 64, q.toNat < 2^55 → ∀ b, el0ReadByte? z q = some b →
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + k then
        v.extractLsb' (8 * (q.toNat - va.toNat)) 8 = b else el0ReadByte? s q = some b) :
    MemAbortCut s z [(true, va, n)] k (byteWrites va v k) := by
  refine ⟨⟨pre, ?_, ?_, ?_, ?_⟩, ?_⟩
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

/-- **Abort of the `split_store_frame` access**: the bytes before the abort (none, or the whole low half) were written in
order. -/
theorem memSplit_store_abortCut {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope u va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises u) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) u = some false) (v : BitVec (n * 8))
    (firstRam : ∀ alt ∈ (translate c (memOf u) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost u (translate c (memOf u) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec (readHalf n * 8)), Frame u x →
      AArch64_MemSingle_set__1 va (readHalf n) acc true false lo x = .ok () t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf n, true)])
    (sep : DescDisjoint u)
    (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn u (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run u = .error (.User (.Error_ExceptionTaken ())) z) :
    ∃ k < n, (k = 0 ∨ k = readHalf n) ∧ MemAbortCut u z [(true, va, n)] k (byteWrites va v k) := by
  obtain ⟨pre, k, hk, hk2, hb, fr⟩ := split_store_frame hW ha64 hB h host scope store gpr memory width aligned crosses little v firstRam secondRam one sep low inj ab
  exact ⟨k, hk, hk2, abortCut_of_bytePrefix low hk pre hb fr⟩

/-- **Abort of the `simd_store_frame` access**: the bytes before the abort (none, or the whole low half) were written in
order. -/
theorem memSimd_store_abortCut {W : Footprint} {sX s : State}
    (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec 64), Frame s x →
      AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair lo x = .ok () t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, 8, true)])
    (sep : DescDisjoint s) (low : va.toNat + 16 ≤ 2^55)
    (inj : El0PAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + 16))
    {z : State} (ab : Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    ∃ k < 16, (k = 0 ∨ k = 8) ∧ MemAbortCut s z [(true, va, 16)] k (byteWrites va value k) := by
  obtain ⟨pre, k, hk, hk2, hb, fr⟩ := simd_store_frame hB h host scope store memory pair eightAligned simd little value firstRam secondRam one sep low inj ab
  exact ⟨k, hk, hk2, abortCut_of_bytePrefix low hk pre hb fr⟩

end

end IsaWitness.Std.Leak
