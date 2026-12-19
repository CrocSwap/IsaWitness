/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedReadAggregateV3

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_bytesV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair :
  Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] :=
      by
  obtain ⟨_, _, I, data, _, width, hp, _, _, _, _, _, ho, _⟩ := hR
  have rel : Rel2.isReleaseAccType acc := ⟨data.data, I.nonsecure, I.plain⟩
  have base := read2_bytesV3 o hw ha ram mem host wb I.el0 rel data va n pair width hp ho
  have finish : ∀ {α : Type} {c : Mem.Call α} {x : α}, BytesV3 W sX (VaRange false va n) c.run →
      c.run s = .ok x t → ExecInvW W sX t ∧ EventsPrefix s t ∧
      ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] := by
    intro α c x hc ok
    obtain ⟨post, p, e⟩ := hc s x t inv ok
    exact ⟨post, p, fun b => (e b).trans (accBytes_one false va n b).symm⟩
  rcases hrun with ok | ⟨rfl, ok⟩
  · refine finish ?_ ok
    simp only [Mem.Call.run, Mem_read__1]
    exact v3_assert_bind _ _ fun _ => v3_map _ base
  · refine finish ?_ ok
    simp only [Mem.Call.run, Mem_read]
    exact v3_assert_bind _ _ fun _ => v3_map _ base

end ReadContract

variable (o : ReadOpen)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem memRead_bytesV3 {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair :
  Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(false, va, n)] :=
  ReadContract.memRead_bytesV3 o.asContract hw ha ram mem host wb hR hrun inv

end IsaWitness.Std.Leak.TypedMem
