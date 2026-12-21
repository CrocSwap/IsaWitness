/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Shims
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

theorem finishTaken {z : State} (ready : StepInt.CycleEpilogueReady z)
    (hb : BttNotReset z.regs) :
    ∃ t, userEnd z = .ok () t ∧ BttNotReset t.regs ∧ t.regs.PSTATE.EL = z.regs.PSTATE.EL := by
  obtain ⟨t, done⟩ := userEnd_ok_of_ready ready
  refine ⟨t, done, ?_, ?_⟩
  · have idle := ((cycleEpilogueReady_iff z).mp ready).1
    change StepInt.userEnd z = .ok () t at done
    rw [userEnd_split] at done
    simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run z idle] at done
    have eq := userEndTail_btt z
    rw [done] at eq
    change t.regs.Branchtypetaken = z.regs.Branchtypetaken at eq
    exact fun reset => hb (eq.symm.trans reset)
  · have eq := userEnd_preservesEL z
    rw [done] at eq
    exact eq

variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

theorem finishRetired {z : State} (ready : CycleExecReady z) :
    ∃ u t, retireEvent z = .ok () u ∧ userEnd u = .ok () t ∧
      BttNotReset t.regs ∧ t.regs.PSTATE.EL = EL0 := by
  obtain ⟨u, event, step, cfg⟩ := pmu_ready_config z ready.1 PMU_EVENT_INST_RETIRED
  have phase : CycleExecReady u := ⟨step, nonSecure_of_config cfg ready.2⟩
  obtain ⟨t, done, kept, level⟩ := finishTaken (exec_to_end phase) step.btt
  exact ⟨u, t, event, done, kept, level.trans step.user.el0⟩

omit [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] in
theorem finishUndefined [undef : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {s : State} (live : CycleExecReady s) (cfg : CycleSynchronousEntryConfig s.regs)
    (enc : __InstrEnc) (word : BitVec 32) :
    ∃ t, execHandler enc word (.Error_Undefined ()) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      BttNotReset t.regs ∧ (t.regs.PSTATE.EL = EL1 ∨ t.regs.PSTATE.EL = EL2) ∧
      ∃ (before : State) (rec : ExceptionRecord), before.regs = s.regs ∧
        rec.exceptype = .Exception_Uncategorized ∧
        Exception.Iesb.Receipt Exception.Iesb.entrySub t.regs.PSTATE.EL rec
          s.regs._PC 0 before t := by
  obtain ⟨el, rec, entry, t, levels, kind, same, _, _, take, fault, level, receipt, _⟩ :=
    undef.undef_take s live cfg.1 cfg.2.1
  have keep := (Decode.takeException_user_eq _ _ _ _ _ _ _
    (by rw [same.1]; exact live.1.btt) (by rw [same.1]; exact live.1.user.aarch64) take).2
  refine ⟨t, ?_, keep, by rw [level]; exact levels, entry, rec, same.1, kind, ?_⟩
  · have a64 : UsingAArch32 () s = .ok false s :=
      Exception.usingAArch32_false s live.1.user.aarch64 (by simp [live.1.user.aa64el0])
    have trapped : ((IsSEE (.Error_Undefined ()) || IsUNDEFINED (.Error_Undefined ())) ||
        IsUNPREDICTABLE (.Error_Undefined ())) = true := rfl
    simp only [execHandler, trapped, ite_true, bind, EStateM.bind, a64,
      Bool.false_eq_true, ite_false]
    exact fault
  · rw [level]
    exact receipt

end IsaWitness.Std.SveV1
