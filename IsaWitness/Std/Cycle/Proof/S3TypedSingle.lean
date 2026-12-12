module
public import IsaWitness.Std.Cycle.Proof.S3TypedMem
public import IsaWitness.Std.Cycle.Proof.S3ReadSimd
public import IsaWitness.Std.Arch.Memory.Internal.StoreVec
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.Cycle.Proof.S3ReadSimd
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

variable {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
  {acc : AccessDescriptor} {aligned pair : Bool} {v : BitVec (n * 8)}

theorem Access.read_exec (a : Access va n acc false) (hw : WriteFpOK W)
    (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (inv : ExecInvW W sX s) (data : DataLoadAcc acc)
    (hp : pair = true → n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (hr : AArch64_MemSingle_read__1 va n acc aligned pair s = .ok v t) :
    ExecInvW W sX t ∧ t.tags = s.tags := by
  obtain ⟨c,scope⟩ := a.scope ram inv
  have memory := memPremises_of_execInvW ram inv mem
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va (a.nonfetch aligned) with
    ⟨alt,pa,attrs,ng,gp,singleton,outcome⟩ | faults
  · suffices Runs (AArch64_MemSingle_read__1 va n acc aligned pair ) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) by
      obtain ⟨x,u,ok,post⟩ := this
      rw [hr] at ok
      cases ok
      exact afterRead inv scope.cfg post
    refine readSingleChunk_run aligned pair scope data memory a.width hp hq ?_ ordered
    intro selected hmem
    rw [singleton, List.mem_singleton] at hmem
    subst selected
    have backed := a.backed (aligned := aligned) ram inv scope.cfg
      (alt := alt) (by rw [singleton]; exact List.mem_singleton_self _) outcome
    exact ⟨pa,attrs,ng,gp,outcome,backed⟩
  · obtain ⟨u,fault,_⟩ := memSingleRead_fault_taken_with_terminal (ReadAbortDone W sX) s va n acc aligned pair
      a.width hq memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (readAbort_entry hw ha inv aligned scope nf))
    rw [hr] at fault
    cases fault

theorem Access.write_exec (a : Access va n acc true) (hw : WriteFpOK W)
    (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (inv : ExecInvW W sX s) (data : DataStoreAcc acc)
    (hp : pair = true → n = 8 ∨ n = 16) (hq : inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (hr : AArch64_MemSingle_set__1 va n acc aligned pair v s = .ok () t) :
    ExecInvW W sX t ∧ t.tags = s.tags := by
  obtain ⟨c,scope⟩ := a.scope ram inv
  have memory := memPremises_of_execInvW ram inv mem
  have nf : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases data.data with h | h <;> rw [h] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va (a.nonfetch aligned) with
    ⟨alt,pa,attrs,ng,gp,singleton,outcome⟩ | faults
  · suffices Runs (AArch64_MemSingle_set__1 va n acc aligned pair v ) s
      (fun _ u => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (Sail.BitVec.castWidth v) u) by
      obtain ⟨x,u,ok,post⟩ := this
      rw [hr] at ok
      cases ok
      exact a.afterWrite ram inv scope.cfg post
    refine storeSingleData_run aligned pair v scope data memory.lse2 memory.noMTE2 a.width hp hq ordered ?_
    intro selected hmem
    rw [singleton, List.mem_singleton] at hmem
    subst selected
    have backed := a.backed (aligned := aligned) ram inv scope.cfg
      (alt := alt) (by rw [singleton]; exact List.mem_singleton_self _) outcome
    exact ⟨pa,attrs,ng,gp,outcome,backed.1,backed.2.1⟩
  · obtain ⟨u,fault,_⟩ := memSingleSet_fault_taken_with_terminal (ReadAbortDone W sX) s va n acc aligned pair v
      a.width hq memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope data.data aligned faults
        (readAbort_entry hw ha inv aligned scope nf))
    rw [hr] at fault
    cases fault

end
end IsaWitness.Std.Leak.TypedMem
