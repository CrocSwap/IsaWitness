/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.SingleWhole
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.PairWhole

/-! # The memory fault cut: single-copy base (D369)

An access in one 16-byte quantity is a single copy: one translation, then all of its bytes or none. If it aborts, no
data byte was performed and memory reads as before (`MemAbortCut` at `n = 0`, no writes). These wrap
`Fault/SingleWhole.single_quantity_{write,read}` and `Fault/PairWhole.pair_quantity_{write,read}`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem accBytes_single_length (w : Bool) (va : BitVec 64) (n : Nat) : (accBytes [(w, va, n)]).length = n := by
  simp [accBytes]

/-- An abort that performed no data byte and changed no readable byte is the empty cut. -/
theorem abortCut_zero {s z : State} {L : List (Bool × BitVec 64 × Nat)} (pos : 0 < (accBytes L).length)
    (h : EventsPrefix s z ∧ dataVATraceV2 (eventDelta s z) = [] ∧
      ∀ q b, el0ReadByte? z q = some b → el0ReadByte? s q = some b) :
    MemAbortCut s z L 0 [] := by
  obtain ⟨pre, tr, fr⟩ := h
  refine ⟨⟨pre, Nat.zero_le _, ?_, ?_, ?_⟩, pos⟩
  · intro b; simp [runBytes, tr, traceBytes]
  · simp [writeVAs]
  · intro q _ b hb
    simp only [lastWrite, List.reverse_nil, List.find?_nil, Option.map_none]
    exact fr q b hb

/-- **Single-copy store abort**: no byte written. -/
theorem memSingle_store_abortCut {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    MemAbortCut s z [(true, va, n)] 0 [] :=
  abortCut_zero (by rw [accBytes_single_length]; omega)
    (single_quantity_write scope store memory noHalves value width quantity little ram inv host sep ab)

/-- **Pair store abort inside one quantity**: no byte written (neither half). -/
theorem memPair_store_abortCut {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) z) :
    MemAbortCut s z [(true, va, n)] 0 [] :=
  abortCut_zero (by rw [accBytes_single_length]; omega)
    (pair_quantity_write scope store gpr memory value width quantity little ram inv host sep ab)

/-- **Single-copy load abort**: no byte read, memory unchanged in the EL0 view. -/
theorem memSingle_load_abortCut {W : Footprint} {sX : State} {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : DescDisjoint s)
    {z : State} (ab : Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) z) :
    MemAbortCut s z [(false, va, n)] 0 [] :=
  abortCut_zero (by rw [accBytes_single_length]; omega)
    (single_quantity_read scope noHalves width dataAcc notOrdered quantity memory little backed inv host sep ab)

end

end IsaWitness.Std.Leak
