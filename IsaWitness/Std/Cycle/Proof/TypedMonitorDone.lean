module
public import IsaWitness.Std.Cycle.Proof.TypedMonitorTrace
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FaultCutDone
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Mem.ExclusiveMonitor
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}

private theorem silent_done (p : EventsPrefix s t) (e : dataVATraceV2 (eventDelta s t) = [])
    (frame : ∀ y : BitVec 64, y.getLsbD 55 = false → el0ReadByte? t y = el0ReadByte? s y) :
    MemDoneCut s t [] [] := by
  refine ⟨p, Nat.le_refl _, ?_, rfl, ?_⟩
  · intro b
    simp [runBytes, e, traceBytes, accBytes]
  · intro q hq b hb
    have bit : q.getLsbD 55 = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow hq]
    rw [frame q bit] at hb
    simpa only [lastWrite, List.reverse_nil, List.find?_nil, Option.map_none] using hb

theorem setExclusive_doneCut (hw : WriteFpOK W) (disj : W.Pairwise Exception.Disj)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t)
    (ready : MonReady (monitorSetState s) .MemOp_LOAD va (n : Int)) (dis : DescDisjoint s) :
    ExecInvW W sX t ∧ MemDoneCut s t [] [] := by
  obtain ⟨post, p, e⟩ := setExclusive_trace hw disj mon ha ram mem inv host width hr
  exact ⟨post, silent_done p e (FlatMon.setExclusive_flat ready dis hr)⟩

theorem exclusivePass_doneCut {b : Bool} (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t)
    (ready : MonReady s .MemOp_STORE va (n : Int)) (dis : DescDisjoint s) :
    ExecInvW W sX t ∧ MemDoneCut s t [] [] := by
  obtain ⟨post, p, e⟩ := exclusivePass_trace hw ha ram mem inv host width hr
  exact ⟨post, silent_done p e (FlatMon.exclusivePass_flat ready dis hr)⟩

end
end IsaWitness.Std.Leak.TypedMem
