/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutPair

/-! # D369/A46: `CutCoupled` for faulting split pairs and SIMD halves

A GPR pair store crossing a 16-byte quantity, or a 16-byte SIMD store aligned only to 8, goes as two halves. If it
faults, nothing or exactly the low half was written (`FaultCutPair`): a prefix of the flat store's byte writes, so
the call step is coupled with no continuation premise (`CutCoupled.store_abort`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem byteWrites_cast (va : BitVec 64) {m m' : Nat} (h : m = m') (v : BitVec m) (k : Nat) :
    byteWrites va (v.cast h) k = byteWrites va v k := by
  subst h; rfl

variable {H : Handler} {s f g : State}

/-- **Faulting split GPR pair** (`writeP va n a true v`, crossing a quantity). -/
theorem CutCoupled.split_store_abort {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg} {v : BitVec (n * 8)}
    {op : State → Call Unit} {cont : Unit → Prog}
    (hs : op s = .mem (.writeP va n acc true v)) (hf : op f = .mem (.writeP va n acc true v))
    (flat : H (op f) f = .ok () g)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (one : ∀ (x t : State) (lo : BitVec (readHalf n * 8)), Frame s x →
      AArch64_MemSingle_set__1 va (readHalf n) acc true false lo x = .ok () t →
      EventsPrefix x t ∧ dataVATraceV2 (eventDelta x t) = [(some va.toNat, readHalf n, true)])
    (sep : DescDisjoint s)
    (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun q => va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n))
    {z : State} (ab : (Mem.Call.writeP va n acc true v).run s = .error (.User (.Error_ExceptionTaken ())) z) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨k, hk, _, cut⟩ := memSplit_store_abortCut hW ha64 hB h host scope store gpr memory width aligned
    crosses little v firstRam secondRam one sep low inj ab
  refine CutCoupled.store_abort (i := k) (.inr (.inl ⟨true, hf⟩)) flat (by rw [hs]; exact ab) ?_ (Nat.le_of_lt hk)
  rw [byteWrites_cast]; exact cut

/-- **Faulting 16-byte SIMD store aligned only to 8** (`writePO va 16 a pair false value`). -/
theorem CutCoupled.simd_store_abort {W : Footprint} {sX : State}
    (hB : Cycle.DataMemoryBacked sX) (h : Cycle.Proof.ExecInvW W sX s)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg} {op : State → Call Unit} {cont : Unit → Prog}
    (pair : Bool) (value : BitVec 128)
    (hs : op s = .mem (.writePO va 16 acc pair false value))
    (hf : op f = .mem (.writePO va 16 acc pair false value))
    (flat : H (op f) f = .ok () g)
    (host : c.regime = .Regime_EL20) (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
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
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨k, hk, _, cut⟩ := memSimd_store_abortCut hB h host scope store memory pair eightAligned simd little value
    firstRam secondRam one sep low inj ab
  refine CutCoupled.store_abort (n := 16) (w := value) (i := k) (.inr (.inr ⟨pair, false, hf⟩)) flat
    (by rw [hs]; exact ab) ?_ (Nat.le_of_lt hk)
  rw [byteWrites_cast]; exact cut

end

end IsaWitness.Std.Leak
