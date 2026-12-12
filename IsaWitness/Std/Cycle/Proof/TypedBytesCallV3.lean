module
public import IsaWitness.Std.Cycle.Proof.TypedBytesReadV3
public import IsaWitness.Std.Cycle.Proof.TypedBytesWriteV3
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.Proof.TypedBytesQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
public import IsaWitness.Std.Cycle.Proof.TypedBytesBind
public import IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
public import IsaWitness.Std.Cycle.Proof.S3TypedSingle
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemQuantities
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1MemRel2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1800000
public section
private theorem nonpair_order_v3 (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (hi : Bool) (w : BitVec (n * 8)) :
    Mem_set__2 va n acc false hi w = Mem_set__2 va n acc false false w := by
  simp only [Mem_set__2, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, pure_bind]

variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_bytesV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] := by
  obtain ⟨_, _, I, data, _, width, hp, _, _, _, _, _, ho, _⟩ := hR
  have rel : Rel2.isReleaseAccType acc := ⟨data.data, I.nonsecure, I.plain⟩
  have base := read2_bytesV3 hw ha ram mem host wb I.el0 rel data va n pair width hp ho
  have finish : ∀ {α : Type} {c : Mem.Call α} {x : α}, BytesV3 W sX (VaRange false va n) c.run →
      c.run s = .ok x t → ExecInvW W sX t ∧ EventsPrefix s t ∧
      ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] := by
    intro α c x hc ok
    obtain ⟨post, p, e⟩ := hc s x t inv ok
    exact ⟨post, p, fun b => (e b).trans (Rel2.accBytes_one false va n b).symm⟩
  rcases hrun with ok | ⟨rfl, ok⟩
  · refine finish ?_ ok
    simp only [Mem.Call.run, Mem_read__1]
    exact v3_assert_bind _ _ fun _ => v3_map _ base
  · refine finish ?_ ok
    simp only [Mem.Call.run, Mem_read]
    exact v3_assert_bind _ _ fun _ => v3_map _ base

theorem memStore_bytesV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi : Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(true, va, n)] := by
  obtain ⟨_, _, I, data, _, width, hp, _, _, _, _, ho, _⟩ := hW
  have rel : Rel2.isReleaseAccType acc := ⟨data.data, I.nonsecure, I.plain⟩
  have finish (u : BitVec (n * 8)) (ok : Mem_set__2 va n acc pair false u s = .ok () t) :
      ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(true, va, n)] := by
    obtain ⟨post, p, e⟩ := write2_bytesV3 hw ha ram mem host wb I.el0 rel data va n pair u
      width (fun h => (hp h).1) ho s () t inv ok
    exact ⟨post, p, fun b => (e b).trans (Rel2.accBytes_one true va n b).symm⟩
  rcases hrun with ok | ⟨rfl, ok⟩ | ⟨rfl, rfl, ok⟩
  · simp only [Mem.Call.run] at ok
    cases pair
    · rw [nonpair_order_v3] at ok
      exact finish w ok
    · rw [(hp rfl).2] at ok
      exact finish w ok
  · simp only [Mem.Call.run, Mem_set__1] at ok
    exact finish _ ok
  · simp only [Mem.Call.run, Mem_set] at ok
    exact finish _ ok

end
end IsaWitness.Std.Leak.TypedMem
