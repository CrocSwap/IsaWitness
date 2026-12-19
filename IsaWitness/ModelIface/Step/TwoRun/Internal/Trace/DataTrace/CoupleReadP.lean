/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatLE
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FlatDescRead
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall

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

theorem coupleReadP {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {pair : Bool} {v u : BitVec (n * 8)} {op : State → Call (BitVec (n * 8))}
    {k : BitVec (n * 8) → Prog} {bytes : Nat → BitVec 8}
    (realOp : op s = .mem (.readP va n acc pair))
    (flatOp : op f = .mem (.readP va n acc pair))
    (ready : ReadReady s va acc n pair) (dis : D sX)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok v t) (flat : H (op f) f = .ok u g)
    (value : u.toNat = FlatLE.leVal bytes va.toNat n)
    (agree : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes (va.toNat + i)))
    (next : ExecInvW W sX t → D t →
      CutCoupled H plainAccsR plainWritesR (k v) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  have hrun := real
  rw [realOp] at hrun
  obtain ⟨post, dis', cut, vals⟩ :=
    memRead_descCut (v := v) (t := t) o hw ha ram mem host wb ready dis (.inl hrun) inv
  have eq : v = u := by
    apply BitVec.eq_of_toNat_eq
    rw [value]
    exact FlatLE.toNat_eq_leVal v bytes va.toNat fun i hi =>
      Option.some.inj ((vals i hi).symm.trans (agree i hi))
  subst u
  refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ (next post dis')
  rw [flatOp]
  exact cut

end ReadContract

variable (o : ReadOpen)
include o
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX)
include hw ha ram mem host wb

theorem ReadOpen.coupleReadP {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {pair : Bool} {v u : BitVec (n * 8)} {op : State → Call (BitVec (n * 8))}
    {k : BitVec (n * 8) → Prog} {bytes : Nat → BitVec 8}
    (realOp : op s = .mem (.readP va n acc pair))
    (flatOp : op f = .mem (.readP va n acc pair))
    (ready : ReadReady s va acc n pair) (dis : DescDisjoint sX)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok v t) (flat : H (op f) f = .ok u g)
    (value : u.toNat = FlatLE.leVal bytes va.toNat n)
    (agree : ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (bytes (va.toNat + i)))
    (next : ExecInvW W sX t → DescDisjoint t →
      CutCoupled H plainAccsR plainWritesR (k v) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f :=
  ReadContract.coupleReadP o.asContract hw ha ram mem host wb realOp flatOp ready dis inv real
    flat value agree next

end IsaWitness.Std.Leak.TypedMem
