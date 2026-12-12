module
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Arch.Memory.Internal.LoadSingle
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
namespace IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
open IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 4096
public section

/-- The read witness uses the same writable GB10 page as the store witness. -/
theorem typed_read_path_sat :
    ∃ (s t : State) (acc : AccessDescriptor) (v : BitVec (8 * 8)),
      WriteFpOK [] ∧ s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ MemPremises s ∧
      ExecInvW [] s s ∧ Leak.TypedMem.Access 0#64 8 acc false ∧ DataLoadAcc acc ∧
      AArch64_MemSingle_read__1 0#64 8 acc true false s = .ok v t ∧
      Path [] s t ∧ ExecInvW [] s t ∧ t.tags = s.tags := by
  have q : inQuantity16 0#64 8 := inQuantity16_of (by decide) (by decide)
  have sc := scope .AccessType_GPR false false (.inl rfl)
  have a : Leak.TypedMem.Access 0#64 8 r0 false :=
    .of_quantity sc.el0 ⟨.inl rfl,sc.nonsecure,sc.plain⟩ rfl (.inr (.inr (.inr (.inl rfl)))) q
  have data := rdData .AccessType_GPR false (.inl rfl)
  have hrun := readSingleChunk_run (n := 8) true false sc data MappedRW.memPremises
    (by decide) (by decide) q (by
      intro alt h
      obtain ⟨attrs,ng,gp,ho⟩ := okAltR .AccessType_GPR false false (.inl rfl) h
      exact ⟨_,_,_,_,ho,a.backed (aligned := true) MappedRW.dataBacked s1_inv sc.cfg h ho⟩)
    (fun _ => rfl)
  obtain ⟨v,t,hr,_⟩ := hrun
  have p : Path [] s1 t := .read a data (by decide) q (fun _ => rfl) hr
  exact ⟨s1,t,r0,v,witFp,rfl,MappedRW.dataBacked,MappedRW.memPremises,s1_inv,a,data,hr,p,
    p.exec witFp rfl MappedRW.dataBacked MappedRW.memPremises s1_inv⟩

end
end IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
