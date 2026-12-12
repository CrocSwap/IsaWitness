/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3RetryEodV2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
public import IsaWitness.Std.Cycle.Proof.S3EarlyEnd
public import IsaWitness.Std.Cycle.Proof.S3UndefinedV2
public import IsaWitness.Std.Cycle.Proof.S3SeeClean
public import IsaWitness.Std.Model.EndOfDecode
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
public section

def RetryHandlerV2 (drawn : __InstrEnc × BitVec 32) (e : exception) (tE t : State) : Prop :=
  execHandler drawn.1 drawn.2 e tE = .error (.User (.Error_ExceptionTaken ())) t ∨
  (e = .Error_ExceptionTaken () ∧ userEnd tE = .ok () t)

theorem retryRun (real : Type) [SailReal real] (drawn : __InstrEnc × BitVec 32)
    {sX u : State} {w : BitVec 32} (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW [.bInt .SEE] sX u)
    (tail : RetryTailV2 real w u) :
    ∃ e tE t, (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM Unit) u = .error (.User e) tE ∧
      RetryEndV2 w drawn e sX tE t ∧ EdscrOk t ∧ RetryHandlerV2 drawn e tE t := by
  have taken : ∀ tE, (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM Unit) u =
      .error (.User (.Error_ExceptionTaken ())) tE → ExcTakenDone [.bInt .SEE] sX tE →
      ∃ e tE t, (__DecodeA64 (real := real) u.regs._PC.toNat w : SailM Unit) u = .error (.User e) tE ∧
        RetryEndV2 w drawn e sX tE t ∧ EdscrOk t ∧ RetryHandlerV2 drawn e tE t := by
    intro tE he hDone
    obtain ⟨cls,hout,t,hend,hed⟩ := excTakenDone_iff.1 hDone
    exact ⟨_,_,_,he,.inr ⟨rfl,.inr ⟨cls,hout,hend⟩⟩,hed,.inr ⟨rfl,hend.1⟩⟩
  unfold RetryTailV2 at tail
  dsimp only at tail
  rcases tail with hB | ⟨hw,hC⟩
  · rcases retryEod ha64 h with hok | ⟨tE,he,hd⟩
    · have hEW := h.1.1
      obtain ⟨t,hh,hexc,hed,_⟩ := undefined_entryV2 u hEW.1 hEW.2.1.1 hEW.2.2.1
        drawn.1 drawn.2 (.Error_Undefined ()) rfl
      refine ⟨.Error_Undefined (),u,t,?_,.inl ⟨rfl,hh,hexc⟩,hed,.inl hh⟩
      rw [hB]; simp only [bind,EStateM.bind,hok]; rfl
    · apply taken tE _ hd
      rw [hB]; simp only [bind,EStateM.bind,he]
  · have hi := retryHintInv h
    rcases retryEod ha64 hi with hok | ⟨tE,he,hd⟩
    · obtain ⟨hel,ho⟩ := earlyEndDone_of_execInvW hi
      obtain ⟨t,hend,hpost,hfinal,hed⟩ := (earlyEndDone_iff _).1 ho
      refine ⟨.Error_ExceptionTaken (),_,t,?_,.inr ⟨rfl,.inl ⟨hw,hel,hpost,hfinal⟩⟩,hed,.inr ⟨rfl,hend⟩⟩
      rw [hC]; simp only [EStateM.bind,hok]; rfl
    · apply taken tE _ hd
      rw [hC]; simp only [EStateM.bind,he]
#print axioms retryRun
end
end IsaWitness.Std.Cycle.Proof
