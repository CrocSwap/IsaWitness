module
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1R
public import IsaWitness.Std.Cycle.Proof.FlatInjRead
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutCall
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



/-- Couple paired stores and pass the preserved address invariant to the continuation. -/
theorem coupleStoreP {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {pair hi : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog} {S : BitVec 64 → Prop}
    (realOp : op s = .mem (.writePO va n acc pair hi w) ∨
      (hi = false ∧ op s = .mem (.writeP va n acc pair w)))
    (flatOp : op f = op s)
    (ready : WriteReady s va acc n pair hi)
    (owned : ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) → S y)
    (dis : DescDisjoint sX)
    (inj : El0PAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (low : va.toNat + n ≤ 2 ^ 55)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : ExecInvW W sX t → DescDisjoint t →
      El0PAInjOn t (fun y => S y ∧ (el0WritePA? t y).isSome) →
      CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  have cutAt := memStore_injCut (w := w) (t := t) hw ha ram mem host wb ready owned dis inj low
  have hrun := real
  rcases realOp with h | ⟨hhi, h⟩
  · rw [h] at hrun
    obtain ⟨post, d, i, cut⟩ := cutAt (.inl hrun) inv
    refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ (next post d i)
    rw [flatOp, h]
    exact cut
  · rw [h] at hrun
    obtain ⟨post, d, i, cut⟩ := cutAt (.inr (.inl ⟨hhi, hrun⟩)) inv
    refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ (next post d i)
    rw [flatOp, h]
    exact cut

end
end IsaWitness.Std.Leak.TypedMem
