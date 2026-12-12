/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveHandlerReady
public import IsaWitness.Chip.GB10.SveReachTop
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Std.UserView.Cycle.Internal.CycleLatchedNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleLatchedNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.CycleExecuteFrames IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

open Cycle Cycle.Proof

/-- The final state is produced by retirement, an exception at decode,
or the undefined instruction handler. -/
@[expose] def SveRetireOrTaken (decode : SailM Unit) (drawn : __InstrEnc × BitVec 32)
    (sX final : State) : Prop :=
  (∃ t u, decode sX = .ok () t ∧ PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧
    userEnd u = .ok () final) ∨
  (∃ ex t, decode sX = .error (.User ex) t ∧
    ((IsExceptionTaken ex = true ∧ userEnd t = .ok () final) ∨
     (ex = .Error_Undefined () ∧ execHandler drawn.1 drawn.2 ex t =
       .error (.User (.Error_ExceptionTaken ())) final)))

theorem sve_retire_or_taken {real : Type} [SailReal real] {s sF sX : State}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s sF sX drawn w) (off : Debug.Off s)
    (out : DecoderOutcome (__DecodeExecute (real := real) .__A64 w) sX)
    (clean : NoME (__DecodeExecute (real := real) .__A64 w) sX)
    (handler : ∀ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) t →
      IsExceptionTaken ex ≠ true → ex = .Error_Undefined () ∧
        CycleSynchronousEntryConfig t.regs ∧ KernelMaintainedCfg t.regs) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      SveRetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn sX final := by
  have ready := out.2.2
  rw [sve_reach_top_eq reach off]
  cases ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX with
  | ok v t =>
    cases v
    rw [ran,cycleOutcomeReady_ok_iff] at ready
    obtain ⟨u,retired,step,cfg⟩ := pmu_ready_config t ready.1 PMU_EVENT_INST_RETIRED
    have endReady := exec_to_end (s := u) ⟨step,nonSecure_of_config cfg ready.2⟩
    obtain ⟨z,done⟩ := userEnd_ok_of_ready endReady
    refine ⟨z,?_,.inl ⟨t,u,ran,retired,done⟩⟩
    simp only [sve_decoded_body,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,
      EStateM.tryCatch,ran,retired,done]
  | error e t =>
    obtain ⟨ex,rfl⟩ := noME_iff.mp clean e t ran
    have restore : EStateM.Backtrackable.restore t (EStateM.Backtrackable.save sX) = t := rfl
    rw [ran] at ready
    by_cases taken : IsExceptionTaken ex = true
    · have endReady : CycleEpilogueReady t := by simpa only [CycleOutcomeReady,taken,ite_true] using ready
      have caught := execHandler_exceptionTaken drawn.1 drawn.2 ex t taken
      obtain ⟨z,done⟩ := userEnd_ok_of_ready endReady
      refine ⟨z,?_,.inr ⟨ex,t,ran,.inl ⟨taken,done⟩⟩⟩
      simp only [sve_decoded_body,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,
        EStateM.tryCatch,ran,restore,caught,done]
    · have exec : CycleExecReady t := by simpa only [CycleOutcomeReady,ite_eq_right taken] using ready
      obtain ⟨rfl,controls,kernel⟩ := handler ex t ran taken
      obtain ⟨z,actual,_⟩ := undefined_entryV2 t exec controls kernel drawn.1 drawn.2 (.Error_Undefined ()) rfl
      refine ⟨z,?_,.inr ⟨_,t,ran,.inr ⟨rfl,actual⟩⟩⟩
      simp only [sve_decoded_body,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,
        EStateM.tryCatch,ran,restore,actual]
      <;> rfl

end IsaWitness.Chip.GB10
end
