/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutBytes

/-! # D369/A46: `CutCoupled` for a faulting quantity-crossing store

A misaligned store crossing a 16-byte quantity goes byte by byte. If it faults after its first `k < n` bytes, those
bytes were written in order (`FaultCutBytes.memBytes_store_abortCut`): the length-`k` prefix of the flat store's
byte writes, at the same payload and width. So the call step is coupled with no continuation premise. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Regime

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

private theorem byteWrites_cast' (va : BitVec 64) {m m' : Nat} (h : m = m') (v : BitVec m) (k : Nat) :
    byteWrites va (v.cast h) k = byteWrites va v k := by
  subst h; rfl

variable {H : Handler} {s f g : State}

/-- **Faulting quantity-crossing store** (`writePO va n acc pair false v`): the byte loop's abort after `k < n`
bytes couples with the flat store. -/
theorem CutCoupled.cross_store_abort {sX : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} {op : State → Call Unit} {cont : Unit → Prog}
    (v : BitVec (n * 8)) (pair : Bool)
    (hs : op s = .mem (.writePO va n acc pair false v)) (hf : op f = .mem (.writePO va n acc pair false v))
    (flat : H (op f) f = .ok () g)
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : DescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : El0PAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (R : State → Prop) (init : R s)
    (same : ∀ t u : State, u.regs = t.regs → u.mem = t.mem → u.events = t.events → R t → R u)
    (one : ∀ (x : BitVec 64) (flag : Bool) (val : BitVec 8) (t u : State), R t →
      AArch64_MemSingle_set__1 x 1 acc flag false val t = .ok () u →
      R u ∧ EventsPrefix t u ∧ dataVATraceV2 (eventDelta t u) = [(some x.toNat, 1, true)])
    {z : State} (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  obtain ⟨k, hk, cut⟩ := memBytes_store_abortCut back inv scope host store memory noHalves v width pair
    misaligned crosses little sep low inj R init same one ab
  refine CutCoupled.store_abort (i := k) (.inr (.inr ⟨pair, false, hf⟩)) flat (by rw [hs]; exact ab) ?_
    (Nat.le_of_lt hk)
  rw [byteWrites_cast']; exact cut

end

end IsaWitness.Std.Leak
