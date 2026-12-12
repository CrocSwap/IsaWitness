/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ReadSuccessAgreement
public import IsaWitness.Std.Cycle.Proof.BtiErrorCalls
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- Attach a register frame or an exact abort projection to the ordinary read receipt. -/
@[expose] def ReadFrameP (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
  ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
    CycleEpilogueReady t ∧ projRegs t = projRegs s

theorem ReadFrameP.result {W : Footprint} {r s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (frame : ReadFrameP s va n acc) (hw : WriteFpOK W)
    (ha : r.regs.PSTATE.nRW = 0#1) (hi : ExecInvP W r s) (hp : MemReadPremise s va n acc) :
    RunOK2 (ExecInvP W r) (fun t => projRegs t = projRegs r) (TakenRegs r) (Mem_read va n acc s) := by
  rcases frame with ⟨v,t,ok,same⟩ | ⟨t,err,ep,proj⟩
  · have inv := memRead_runOK2_of_premise hw ha hi.1 hp
    rw [ok] at inv ⊢
    exact (runOK2_ok _ _).2 ⟨(runOK2_ok _ _).1 inv, by rw [same]; exact hi.2⟩
  · rw [err]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem readExclusive_frame {x s : State} (h : ExecW x s) {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg} (args : ExclReadArgs s va n acc c) :
    ReadFrameP s va n acc := by
  obtain ⟨scope,gpr,ex,rcw,mem,little,width,back⟩ := args
  exact exclusiveMemRead_normal_or_fault_with_terminal scope gpr ex rcw mem little width back
    (abort_projection_terminal h (by rw [gpr]; rfl))

end
end IsaWitness.Std.Cycle.Proof
