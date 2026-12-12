module
public import IsaWitness.Std.Cycle.Proof.S3TypedPath
public import IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischargeRel2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Arch.Memory.Internal.StoreProof

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.TypedMem
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 4096
public section

/-- A real eight-byte write through the GB10 writable mapping, including the actual
successful Sail result and the invariant on both sides. -/
theorem typed_write_path_sat :
    ∃ (s t : State) (acc : AccessDescriptor),
      WriteFpOK [] ∧ s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ MemPremises s ∧
      ExecInvW [] s s ∧ Leak.TypedMem.Access 0#64 8 acc true ∧ DataStoreAcc acc ∧
      AArch64_MemSingle_set__1 0#64 8 acc true false 0 s = .ok () t ∧
      Path [] s t ∧ ExecInvW [] s t ∧ t.tags = s.tags := by
  have q : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have a : Leak.TypedMem.Access 0#64 8 dacc true :=
    .of_quantity d_el0 ⟨.inl rfl,scope.nonsecure,d_plain⟩ rfl (.inr (.inr (.inr (.inl rfl)))) q
  have data : DataStoreAcc dacc :=
    ⟨.inl rfl,rfl,rfl,d_splain.1,d_splain.2.1,d_splain.2.2.2.2.2⟩
  obtain ⟨_,t,hr,_⟩ := storeSingleData_run (n := 8) true false 0 scope data
    MappedRW.lse2 MappedRW.noMTE2 (by decide) (by decide) q (fun _ => rfl) (hall true 8 (by decide))
  have p : Path [] s1 t := .write a data (by decide) q (fun _ => rfl) hr
  exact ⟨s1,t,dacc,witFp,rfl,MappedRW.dataBacked,MappedRW.memPremises,s1_inv,a,data,hr,p,
    p.exec witFp rfl MappedRW.dataBacked MappedRW.memPremises s1_inv⟩

end
end IsaWitness.Chip.GB10.S3StoreOkSat
