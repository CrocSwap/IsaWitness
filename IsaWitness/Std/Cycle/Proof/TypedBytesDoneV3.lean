module
public import IsaWitness.Std.Cycle.Proof.TypedBytesCallV3
public import IsaWitness.Std.Cycle.Proof.TypedBytesDone
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDoneRW
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1800000
public section
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_doneCutV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemFaultCutV3 s t [(false, va, n)] (accBytes [(false, va, n)]).length [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨_, _, ev⟩ := memRead_bytesV3 hw ha ram mem host wb hR hrun inv
  obtain ⟨post, cut, val⟩ := memRead_doneCut hw ha ram mem host wb hR hdis hrun inv
  exact ⟨post, ⟨cut, by rw [List.take_length]; exact ev⟩, val⟩

theorem memStore_doneCutV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hinj : El0PAInjOn s (fun y => y.toNat ∈ (List.range n).map (va.toNat + ·))) (hdis : DescDisjoint s)
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ MemFaultCutV3 s t [(true, va, n)] (accBytes [(true, va, n)]).length (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  obtain ⟨_, _, ev⟩ := memStore_bytesV3 hw ha ram mem host wb hW hrun inv
  obtain ⟨post, cut⟩ := memStore_doneCut hw ha ram mem host wb hW hinj hdis low hrun inv
  exact ⟨post, ⟨cut, by rw [List.take_length]; exact ev⟩⟩

end
end IsaWitness.Std.Leak.TypedMem
