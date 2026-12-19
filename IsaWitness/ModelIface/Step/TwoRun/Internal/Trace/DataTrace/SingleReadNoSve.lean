/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadContract

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
theorem noTme {W : Footprint} {sX s : State} (inv : ExecInvW W sX s) :
    featureAt s.regs .FEAT_TME = false := inv.1.1.2.1.1.2.1
namespace ReadContract
variable {D : State → Prop} (o : ReadContract D)
include o
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

public theorem read_noSve (a : Access va n acc false)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t := by
  obtain ⟨_, h2⟩ := o.singleV2 va n acc aligned pair s t v a
    (o.memory ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (o.walkV2 a ram inv wb (o.controls ram inv host) aligned) hr
  obtain ⟨hp, he⟩ := o.singleV3 va n acc aligned pair s t v a
    (o.memory ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (o.walkV3 a ram inv wb (o.controls ram inv host) aligned) hr
  exact ⟨hp, runBytesV3_eq_iff_of_traceEq (he.trans h2.symm)⟩

end ReadContract

variable (o : ReadOpen)
include o
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

public theorem ReadOpen.read_noSve (a : Access va n acc false)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    EventsPrefix s t ∧ NoSveData s t ∧ runBytesV3 s t = runBytes s t :=
  ReadContract.read_noSve o.asContract a ram mem host wb inv hr

end IsaWitness.Std.Leak.TypedMem
