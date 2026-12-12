module
public import IsaWitness.Std.Cycle.Proof.IrqNoDataV3
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem irqEnd_noDataV3 {s u t : State} {req : InterruptReq} {ex : exception}
    (exec : CycleExecReady s) (cfg : CycleInterruptEntryConfig s.regs)
    (irq : TakePendingInterrupts req s = .error (.User ex) u)
    (finish : SyncEnd u t) (ready : CycleEpilogueReady u) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_trans (takePending_noDataV3 exec cfg irq) (syncEnd_noDataV3 finish ready)

theorem irqCycle_noDataV3 {inv : InventoryWitnesses} {s a u t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypBase inv s c acc) {req : InterruptReq} {ex : exception}
    (draw : cycleDraws s = .ok req a) (irq : TakePendingInterrupts req a = .error (.User ex) u)
    (finish : SyncEnd u t) (ready : CycleEpilogueReady u) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have eq := cycleDraws_state draw
  subst a
  exact irqEnd_noDataV3 ((cycleExecReady_iff s).2
    ⟨userReadyCycle_to_stepReady H.ready H.hnoReset, H.nonSecure⟩) H.intCfg irq finish ready

end
end IsaWitness.Std.Cycle.Proof
