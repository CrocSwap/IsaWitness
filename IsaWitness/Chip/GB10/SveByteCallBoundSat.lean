/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteCallBound
public import IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Proof.S3WriteFpSee
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Base.Schema.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 4096
public section

/-- One mapped instruction state supports both arms, including the EL3 handler
obligation and actual SVE descriptors. -/
theorem sveCall_runOK2_sat :
    ∃ (W : Footprint) (s : State) (r w : AccessDescriptor),
      WriteFpOK W ∧ s.regs.PSTATE.nRW = 0#1 ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧
      ExecInvW W s s ∧
      (∀ e, EL3TrapCallR s e →
        RunOK2 (ExecInvW W s) (ExecW s) (ExcTakenDone W s) ((Call.exc e).run s)) ∧
      SveByteReadQ s 1 r ∧ SveByteWriteQ s 1 w ∧
      CensusEncQSve s (.mem (.read 0#64 1 r)) ∧ CensusEncQSve s (.mem (.write 0#64 1 w 0)) ∧
      RunOK2 (ExecInvW W s) (ExecW s) (ExcTakenDone W s) (Mem_read 0#64 1 r s) ∧
      RunOK2 (ExecInvW W s) (ExecW s) (ExcTakenDone W s) (Mem_set 0#64 1 w 0 s) := by
  let W : Footprint := [.bInt .SEE]
  have hw : WriteFpOK W := writeFpOK_SEE
  have hi : ExecInvW W s1 s1 := ⟨s1_inv.1,Exception.restore_self W s1.regs⟩
  have hel : ∀ e, EL3TrapCallR s1 e →
      RunOK2 (ExecInvW W s1) (ExecW s1) (ExcTakenDone W s1) ((Call.exc e).run s1) :=
    fun e => el3Traps_of_gapFp e ⟨[],[],rfl,fun _ h => absurd h List.not_mem_nil⟩ hw hw.2.1 rfl hi
  let r := Mem.accSVEV2 .MemOp_LOAD false true true dacc s1.regs
  let w := Mem.accSVEV2 .MemOp_STORE false true true dacc s1.regs
  have hr : SveByteReadQ s1 1 r := sveByteReadQ_accSVEV2 s1 false true true dacc
  have hwq : SveByteWriteQ s1 1 w := sveByteWriteQ_accSVEV2 s1 false true true dacc
  have cr : CensusEncQSve s1 (.mem (.read 0#64 1 r)) := ⟨fun _ => Or.inr hr,trivial⟩
  have cw : CensusEncQSve s1 (.mem (.write 0#64 1 w 0)) := ⟨fun _ => Or.inr hwq,trivial⟩
  exact ⟨W,s1,r,w,hw,rfl,MappedRW.dataBacked,MappedRW.memPremises,hi,hel,hr,hwq,cr,cw,
    sveCall_runOK2 hw rfl MappedRW.dataBacked MappedRW.memPremises hi
      (.mem (.read 0#64 1 r)) (by simp [Call.kind,Mem.Call.kind]) cr hel,
    sveCall_runOK2 hw rfl MappedRW.dataBacked MappedRW.memPremises hi
      (.mem (.write 0#64 1 w 0)) (by simp [Call.kind,Mem.Call.kind]) cw hel⟩

end
end IsaWitness.Chip.GB10.S3StoreOkSat
