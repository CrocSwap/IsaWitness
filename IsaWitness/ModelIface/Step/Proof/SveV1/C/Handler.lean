/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.OutcomeDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleSErrorDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleNoMEDefs
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.Cycle.Interface.SveV1.C
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogueLevel
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.CycleExecuteFrames
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 20000
open IsaWitness.Std.UserView.LocAlg

variable [IsaWitness.ModelIface.Step.StepFacts]

variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

theorem cycleNoME (decode : SailM Unit) {s : State} (drawn : __InstrEnc × BitVec 32)
    (ready : CycleOutcomeReady CycleExecReady StepInt.CycleEpilogueReady (decode s))
    (clean : NoME decode s)
    (handler : ∀ ex t, decode s = .error (.User ex) t →
      IsExceptionTaken ex ≠ true → CycleExecReady t →
      NoME (execHandler drawn.1 drawn.2 ex) t ∧
      StepInt.CycleEpilogueReady (stateOf (execHandler drawn.1 drawn.2 ex t))) :
    NoME (do sailTryCatch (do decode; retireEvent) (execHandler drawn.1 drawn.2)
             userEnd) s := by
  unfold retireEvent
  cases ran : decode s with
  | ok v t =>
    rw [ran, cycleOutcomeReady_ok_iff] at ready
    obtain ⟨z, retired, step, cfg⟩ := pmu_ready_config t ready.1 PMU_EVENT_INST_RETIRED
    have endReady := exec_to_end (s := z) ⟨step, nonSecure_of_config cfg ready.2⟩
    simpa only [NoME, bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
      ran, retired] using (show NoME userEnd _ from userEnd_noModelError endReady)
  | error e t =>
    obtain ⟨ex, rfl⟩ := noME_iff.mp clean e t ran
    have restore : EStateM.Backtrackable.restore t (EStateM.Backtrackable.save s) = t := rfl
    rw [ran] at ready
    by_cases taken : IsExceptionTaken ex = true
    · have endReady : StepInt.CycleEpilogueReady t := by
        simpa only [CycleOutcomeReady, taken, ite_true] using ready
      have caught : execHandler drawn.1 drawn.2 ex t = .ok () t :=
        execHandler_exceptionTaken drawn.1 drawn.2 ex t taken
      simpa only [NoME, bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        ran, restore, caught] using (show NoME userEnd _ from userEnd_noModelError endReady)
    · have exec : CycleExecReady t := by
        simpa only [CycleOutcomeReady, ite_eq_right taken] using ready
      obtain ⟨ok, post⟩ := handler ex t ran taken exec
      have finish : NoME (execHandler drawn.1 drawn.2 ex >>= fun _ => userEnd) t := by
        refine noME_bind ok fun _ z done => ?_
        rw [done] at post
        exact userEnd_noModelError post
      simpa only [NoME, bind, EStateM.bind, sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
        ran, restore] using finish

theorem handlerReadyOf (decode : SailM Unit) {s : State} (drawn : __InstrEnc × BitVec 32)
    (safe : AvoidsSErrorAt decode s) (noSee : Decode.NoSee (decode s))
    (ex : exception) (t : State) (ran : decode s = .error (.User ex) t)
    (nt : IsExceptionTaken ex ≠ true) (phase : CycleExecReady t)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true →
      ∃ u, execHandler drawn.1 drawn.2 ex t = .error (.User (.Error_ExceptionTaken ())) u ∧
        StepInt.CycleEpilogueReady u) :
    NoME (execHandler drawn.1 drawn.2 ex) t ∧ AvoidsSErrorAt (execHandler drawn.1 drawn.2 ex) t ∧
      StepInt.CycleEpilogueReady (stateOf (execHandler drawn.1 drawn.2 ex t)) := by
  by_cases trap : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true
  · obtain ⟨u, actual, epi⟩ := trapped trap
    refine ⟨noME_iff.mpr ?_, ?_, by rw [actual]; exact epi⟩
    · intro e z err
      rw [actual] at err
      cases err
      exact ⟨_, rfl⟩
    · intro b z err
      rw [actual] at err
      cases err
  · rw [ran] at noSee
    change IsSEE ex = false at noSee
    have actual : execHandler drawn.1 drawn.2 ex t = .error (.User ex) t := by
      simp only [execHandler, noSee, Bool.false_or, ite_eq_right trap, ite_eq_right nt]
      rfl
    refine ⟨noME_iff.mpr ?_, ?_, by rw [actual]; exact exec_to_end phase⟩
    · intro e z err
      rw [actual] at err
      cases err
      exact ⟨_, rfl⟩
    · intro b z err
      rw [actual] at err
      exact safe b z (ran.trans err)

end IsaWitness.Std.SveV1
