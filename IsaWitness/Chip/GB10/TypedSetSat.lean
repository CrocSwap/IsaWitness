module
public import IsaWitness.Chip.GB10.TypedMonitorSat
import all IsaWitness.Chip.GB10.TypedMonitorSat
import all IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.Cycle.Proof.S3GapExclusive
import all IsaWitness.Std.Arch.Memory.Internal.ExclusiveMonitor
import all IsaWitness.Std.Arch.Memory.Defs.ExclusiveMonitor
import all IsaWitness.Std.Kit.Memory.Internal.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 4096
public section

set_option maxHeartbeats 3000000 in
private theorem monitor_fp : WriteFpOK [.bBool .__ExclusiveMonitorSet] := by
  refine writeFpOK_of_strict fun el hel => ?_
  unfold Exception.Disj
  rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem typed_set_path_sat :
    ∃ (W : Footprint) (s t : State), WriteFpOK W ∧ Loc.bBool .__ExclusiveMonitorSet ∈ W ∧
      s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ MemPremises s ∧ ExecInvW W s s ∧
      AArch64_SetExclusiveMonitors 0#64 8 s = .ok () t ∧
      Path W s t ∧ ExecInvW W s t ∧ Leak.EventsPrefix s t ∧ t.tags = s.tags := by
  let W : Footprint := [.bBool .__ExclusiveMonitorSet]
  have hm : Loc.bBool .__ExclusiveMonitorSet ∈ W := .head _
  have hi : ExecInvW W s1 s1 := ⟨s1_inv.1,Exception.restore_self W s1.regs⟩
  have hi1 := execInvW_setExclusiveMonitor monitor_fp.2.1 hm hi
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts hi1 .MemOp_LOAD
  obtain ⟨c,sc⟩ := inScope_of_execInvW MappedRW.dataBacked hi1 0#64 _ el ss k p
  have ok : ∃ t, AArch64_SetExclusiveMonitors 0#64 8 s1 = .ok () t := by
    rw [setExclusiveMonitors_run,setMonitor]
    have wrote : writeReg Register.__ExclusiveMonitorSet true s1 = .ok () (monitorSetState s1) := rfl
    rw [bind_okS wrote]
    obtain ⟨_,t,h⟩ := aligned_check sc sec (fun _ => pure ()) (fun _ _ _ z => ⟨(),z,rfl⟩)
    exact ⟨t,h⟩
  obtain ⟨t,hr⟩ := ok
  have w : Leak.SizeOK 8 := .inr (.inr (.inr (.inl rfl)))
  exact ⟨W,s1,t,monitor_fp,hm,rfl,MappedRW.dataBacked,MappedRW.memPremises,hi,hr,
    .setExclusive w hm hr, setExclusive_exec monitor_fp monitor_fp.2.1 hm rfl MappedRW.dataBacked
      MappedRW.memPremises hi w hr⟩

end
end IsaWitness.Chip.GB10.S3StoreOkSat
