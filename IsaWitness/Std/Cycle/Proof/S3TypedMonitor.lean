module
public import IsaWitness.Std.Cycle.Proof.S3TypedMem
public import IsaWitness.Std.Cycle.Proof.S3GapExclusive
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemMonitor
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemBounds
import all IsaWitness.Std.Cycle.Proof.S3GapExclusive
import all IsaWitness.Std.Cycle.Proof.S3ExclusiveCall
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}

theorem setExclusive_exec (hw : WriteFpOK W) (disj : W.Pairwise Exception.Disj)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (width : SizeOK n) (hr : AArch64_SetExclusiveMonitors va (n : Int) s = .ok () t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ t.tags = s.tags := by
  have inv1 := execInvW_setExclusiveMonitor disj mon inv
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts inv1 .MemOp_LOAD
  obtain ⟨c,scope⟩ := inScope_of_execInvW ram inv1 va _ el ss k p
  have memory := memPremises_of_execInvW ram inv1 mem
  have bound := (size_bounds width).2
  have h := setExclusive_runOK2 hw disj mon ha inv scope memory sec bound
  rw [hr] at h
  exact ⟨h,setExclusive_frame scope memory sec bound hr⟩

theorem exclusivePass_exec {b : Bool} (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1)
    (ram : DataMemoryBacked sX) (mem : MemPremises sX) (inv : ExecInvW W sX s)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ t.tags = s.tags := by
  obtain ⟨el,ss,k,p,sec⟩ := monitorAccess_facts inv .MemOp_STORE
  obtain ⟨c,scope⟩ := inScope_of_execInvW ram inv va _ el ss k p
  have memory := memPremises_of_execInvW ram inv mem
  have bound := (size_bounds width).2
  have h := exclusivePass_runOK2 hw ha inv scope memory sec bound
  rw [hr] at h
  exact ⟨h,exclusivePass_frame scope memory sec bound hr⟩

end
end IsaWitness.Std.Leak.TypedMem
