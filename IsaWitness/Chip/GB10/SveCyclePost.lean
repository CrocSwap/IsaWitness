/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- Continue an actual decoder result through the retirement event, handler
and epilogue. The handler premise is needed only for a non-taken exception. -/
theorem sve_cycle_post {real : Type} [SailReal real] {w : BitVec 32} {s : State}
    (drawn : __InstrEnc × BitVec 32)
    (out : DecoderOutcome (__DecodeExecute (real := real) .__A64 w) s)
    (clean : NoME (__DecodeExecute (real := real) .__A64 w) s)
    (handler : ∀ ex t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User ex) t →
      IsExceptionTaken ex ≠ true → CycleExecReady t →
      NoME (execHandler drawn.1 drawn.2 ex) t ∧ CycleEpilogueReady (stateOf (execHandler drawn.1 drawn.2 ex t))) :
    NoME (do
      sailTryCatch (do
          __DecodeExecute (real := real) .__A64 w
          PMUEvent PMU_EVENT_INST_RETIRED)
        (execHandler drawn.1 drawn.2)
      userEnd) s := by
  have ready := out.2.2
  cases ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s with
  | ok v t =>
    rw [ran,cycleOutcomeReady_ok_iff] at ready
    obtain ⟨z,retired,step,cfg⟩ := pmu_ready_config t ready.1 PMU_EVENT_INST_RETIRED
    have endReady := exec_to_end (s := z) ⟨step,nonSecure_of_config cfg ready.2⟩
    simpa only [NoME,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,EStateM.tryCatch,
      ran,retired] using userEnd_noModelError endReady
  | error e t =>
    obtain ⟨ex,rfl⟩ := noME_iff.mp clean e t ran
    have restore : EStateM.Backtrackable.restore t (EStateM.Backtrackable.save s) = t := rfl
    rw [ran] at ready
    by_cases taken : IsExceptionTaken ex = true
    · have endReady : CycleEpilogueReady t := by simpa only [CycleOutcomeReady,taken,ite_true] using ready
      have caught := execHandler_exceptionTaken drawn.1 drawn.2 ex t taken
      simpa only [NoME,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,EStateM.tryCatch,
        ran,restore,caught] using userEnd_noModelError endReady
    · have exec : CycleExecReady t := by simpa only [CycleOutcomeReady,ite_eq_right taken] using ready
      obtain ⟨ok,post⟩ := handler ex t ran taken exec
      have finish : NoME (execHandler drawn.1 drawn.2 ex >>= fun _ => userEnd) t := by
        refine noME_bind ok fun _ z done => ?_
        rw [done] at post
        exact userEnd_noModelError post
      simpa only [NoME,bind,EStateM.bind,sailTryCatch,PreSail.sailTryCatch,EStateM.tryCatch,ran,restore] using finish

end IsaWitness.Chip.GB10
end
