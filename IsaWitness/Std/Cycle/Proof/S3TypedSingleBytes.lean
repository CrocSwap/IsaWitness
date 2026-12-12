module
public import IsaWitness.Std.Cycle.Proof.S3TypedWalkTrace
public import IsaWitness.Std.Cycle.Proof.S3DebugTxUnreachable
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1RRel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

private theorem controls (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    (Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false) ∧
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (ram.cfg 0#64)
  obtain ⟨_, FX⟩ := cfgAt_facts hc
  obtain ⟨_, F⟩ := cfgAt_facts ((inv.1.1.2.2.2.2.1 0#64).trans hc)
  have hstep := inv.1.1.1.1
  refine ⟨⟨F.tlb, ?_⟩, F.regime.trans (FX.regime.symm.trans host), hstep.off.mdscr.2,
    (Debug.edscrHaltFields (Register._EDSCR.get s.regs)
      (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)).1.symm.trans
        (edscr_of_noHalt hstep.off.noHalt).1⟩
  have hr := F.rme
  unfold Translate.runVal HaveRME at hr
  rw [feature_run] at hr
  exact Option.some.inj hr

private theorem noTme (inv : ExecInvW W sX s) : featureAt s.regs .FEAT_TME = false :=
  inv.1.1.2.1.1.2.1

/-- Exact byte agreement for a successful typed single-copy read. -/
public theorem Access.read_bytes (a : Access va n acc false)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    EventsPrefix s t ∧ runBytes s t = accBytes [(false, va, n)] := by
  obtain ⟨hp, he⟩ := single_read_trace va n acc aligned pair s t v a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_trace ram inv wb (controls ram inv host) aligned) hr
  exact ⟨hp, by rw [runBytes, he, Rel2.tb_ab]⟩

/-- Exact byte agreement for a successful typed single-copy write. -/
public theorem Access.write_bytes (a : Access va n acc true)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s)
    (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) :
    EventsPrefix s t ∧ runBytes s t = accBytes [(true, va, n)] := by
  obtain ⟨hp, he⟩ := single_write_trace va n acc aligned pair v s t a
    (memPremises_of_execInvW ram inv mem).noMTE2 (noTme inv) inv.1.1.1.1.off.speIdle
    (a.walk_trace ram inv wb (controls ram inv host) aligned) hr
  exact ⟨hp, by rw [runBytes, he, Rel2.tb_ab]⟩

end IsaWitness.Std.Leak.TypedMem
