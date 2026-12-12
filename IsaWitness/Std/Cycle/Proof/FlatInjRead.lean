/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FlatDescRead
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatInjTaken
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
public import IsaWitness.Std.Cycle.Proof.TypedBytesDone
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatDescTaken
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1800000
public section

theorem inj_at_call {W : Footprint} {sX s : State} {S : BitVec 64 → Prop}
    (h : El0PAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (inv : ExecInvW W sX s) : El0PAInjOn s (fun y => S y ∧ (el0WritePA? s y).isSome) :=
  h.writable_of_taken inv.1.1.2.2.2.2.2 inv.1.1.2.2.2.2.1

variable {S : BitVec 64 → Prop}
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_injCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint sX)
    (inj : El0PAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ DescDisjoint t ∧
      El0PAInjOn t (fun y => S y ∧ (el0WritePA? t y).isSome) ∧
      MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨post, cut⟩ := memRead_doneCut hw ha ram mem host wb hR
    (descDisjoint_at_call hdis inv) hrun inv
  exact ⟨post, descDisjoint_at_call hdis post, inj_at_call inj post, cut⟩

theorem memStore_injCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (owned : ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) → S y) (hdis : DescDisjoint sX)
    (inj : El0PAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ DescDisjoint t ∧
      El0PAInjOn t (fun y => S y ∧ (el0WritePA? t y).isSome) ∧
      MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  have hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·)) := by
    intro y hy
    have wr := el0WritePA_of_ready (c := .writePO va n acc pair hi w) (s := s) hW y
    apply inj_at_call inj inv y
    exact ⟨owned y hy, wr (by simpa [accVAs, memAccs] using hy)⟩
  obtain ⟨post, cut⟩ := memStore_doneCut hw ha ram mem host wb hW hinj
    (descDisjoint_at_call hdis inv) low hrun inv
  exact ⟨post, descDisjoint_at_call hdis post, inj_at_call inj post, cut⟩

end
end IsaWitness.Std.Leak.TypedMem
