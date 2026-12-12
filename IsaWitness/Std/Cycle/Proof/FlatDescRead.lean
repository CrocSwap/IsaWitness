/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem descDisjoint_at_call {W : Footprint} {sX s : State} (h : DescDisjoint sX)
    (inv : ExecInvW W sX s) : DescDisjoint s :=
  h.of_taken inv.1.1.2.2.2.2.2 inv.1.1.2.2.2.2.1

variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_descCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint sX)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ DescDisjoint t ∧ MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨post, cut⟩ := memRead_doneCut hw ha ram mem host wb hR
    (descDisjoint_at_call hdis inv) hrun inv
  exact ⟨post, descDisjoint_at_call hdis post, cut⟩

theorem memStore_descCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·))) (hdis : DescDisjoint sX)
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ DescDisjoint t ∧ MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  obtain ⟨post, cut⟩ := memStore_doneCut hw ha ram mem host wb hW hinj
    (descDisjoint_at_call hdis inv) low hrun inv
  exact ⟨post, descDisjoint_at_call hdis post, cut⟩

end
end IsaWitness.Std.Leak.TypedMem

