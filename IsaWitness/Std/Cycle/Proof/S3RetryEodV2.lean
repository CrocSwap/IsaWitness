/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ScopedV2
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

theorem retryEod {sX u : State} (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : ExecInvW [.bInt .SEE] sX u) :
    __ArmCertEndOfDecode () u = .ok () u ∨
    ∃ tE, __ArmCertEndOfDecode () u = .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExcTakenDone [.bInt .SEE] sX tE := by
  have hEW := (execInv_iff.1 (execInvW_iff.1 h).1).1
  have ready := ((cycleExecReady_iff _).1 hEW.1).1.user
  cases hbti : featureAt u.regs .FEAT_BTI
  · exact .inl (eod_off u hbti)
  · rw [eod_on_btc u hbti ready.aarch64 ready.aa64el0, btc_run u hbti ready.aarch64 ready.aa64el0]
    split
    · rw [bteAt_run]
      obtain ⟨tE, el, rec, hrun, hEp, hel, _, hNoFar, hRec, _, hEdscr⟩ :=
        branchTargetException_call_from_s (pcBits u) u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW h)
      exact .inr ⟨tE, hrun, excTakenDone_of_receipt writeFpOK_SEE ha64 h hel hEp hNoFar hRec hEdscr⟩
    · exact .inl rfl

theorem retryHintInv {sX u : State} (h : ExecInvW [.bInt .SEE] sX u) :
    ExecInvW [.bInt .SEE] sX (BtiStep.bumpsState [4018] {u with regs := Register.SEE.set 104 u.regs}) :=
  execInvW_of_same (execInvW_set_see _ (BtiStep.see_frames 104) h) rfl rfl rfl
#print axioms retryEod
#print axioms retryHintInv
end
end IsaWitness.Std.Cycle.Proof
