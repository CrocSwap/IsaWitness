/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.PstateWriteReady
public import IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
public import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import all IsaWitness.Std.Arch.Exception.Internal.Run

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Register observations needed to carry the execution phase across a system
register write. EDSCR's status and two control bits suffice even when its
debug transfer flags change. -/
structure MsrPhaseAgreement (before after : Regs) : Prop where
  query : Agree FlagQuery.branchReads before after
  level : after.PSTATE.EL = before.PSTATE.EL
  width : after.PSTATE.nRW = before.PSTATE.nRW
  ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get after) = _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get before)
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get after) = _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get before)
  hde : _get_EDSCR_Type_HDE (Exception.edscrB after) = _get_EDSCR_Type_HDE (Exception.edscrB before)
  tda : _get_EDSCR_Type_TDA (Exception.edscrB after) = _get_EDSCR_Type_TDA (Exception.edscrB before)
  status : _get_EDSCR_Type_STATUS (Exception.edscrB after) = _get_EDSCR_Type_STATUS (Exception.edscrB before)
  oseccr : Register.OSECCR_EL1.get after = Register.OSECCR_EL1.get before
  edecr : Register.EDECR.get after = Register.EDECR.get before
  idle : Register.SPESampleInFlight.get after = Register.SPESampleInFlight.get before
  upper : noAArch32Above after ↔ noAArch32Above before
  security : SecurityEncodingValid after ↔ SecurityEncodingValid before
  aa64 : featureAt after .FEAT_AA64EL0 = featureAt before .FEAT_AA64EL0
  pmu : PmuCountersWellFormed after ↔ PmuCountersWellFormed before
  emulator : EmulatorTerminationOff after ↔ EmulatorTerminationOff before
  edesr : EdesrZero after ↔ EdesrZero before
  branch : BttNotReset after ↔ BttNotReset before
  nonsecure : NonSecureCycle after ↔ NonSecureCycle before

theorem cycleExecReady_of_msrPhaseAgreement {s t : State} (agree : MsrPhaseAgreement s.regs t.regs)
    (phase : CycleExecReady s) : CycleExecReady t := by
  obtain ⟨step, secure⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨word, edscr, hde, tda, status⟩ := step.off.noHalt.edscr
  obtain ⟨u, before, _⟩ := edscr s ⟨rfl, rfl, rfl, rfl⟩
  rw [Exception.edscr_read_run] at before
  have decoded := (EStateM.Result.ok.inj before).1
  have profiler := actionRequires_run (FlagQuery.statisticalProfilingQuery ()) (V := FlagQuery.branchReads) (fun _ h => h)
  have branch := actionRequires_run (FlagQuery.branchRecordAllowedQuery s.regs.PSTATE.EL) (V := FlagQuery.branchReads) (fun _ h => h)
  have spe : Debug.Answers (StatisticalProfilingEnabled ()) t false :=
    flagQueryAnswers profiler (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled _)
      (CycleReads.sp_keep ()) agree.query step.off.speOff
  have brbe : Debug.Answers (BranchRecordAllowed t.regs.PSTATE.EL) t false := by
    rw [agree.level]
    exact flagQueryAnswers branch (CycleReads.QueryAuto.ArmFull.Functions.BranchRecordAllowed _)
      (CycleReads.br_keep _) agree.query step.off.brbeOff
  obtain ⟨_, raw, _⟩ := Debug.edeccr_answers s s ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, zero, _⟩ := step.off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  have zeroBefore := (EStateM.Result.ok.inj (raw.symm.trans zero)).1
  have zeroAfter : Debug.Answers (EDECCR_read ()) t 0#32 := by
    rw [← zeroBefore, ← agree.oseccr]
    exact Debug.edeccr_answers t
  apply (cycleExecReady_iff t).2
  refine ⟨⟨⟨?_, ⟨⟨_, Debug.edscr_answers t, ?_, ?_, ?_⟩, zeroAfter, ?_⟩,
      spe, agree.idle.trans step.off.speIdle, brbe⟩,
    ⟨agree.level.trans step.user.el0, agree.width.trans step.user.aarch64,
     agree.upper.mpr step.user.noAArch32Above, agree.security.mpr step.user.securityEncoding,
     agree.aa64.trans step.user.aa64el0, agree.pmu.mpr step.user.pmuCounters⟩,
    ⟨agree.emulator.mpr step.cycle.emulatorOff, agree.edesr.mpr step.cycle.edesrZero⟩,
    agree.branch.mpr step.btt⟩, agree.nonsecure.mpr secure⟩
  · simpa only [agree.ss, agree.mde] using step.off.mdscr
  · rwa [agree.hde, decoded]
  · rwa [agree.tda, decoded]
  · rwa [agree.status, decoded]
  · simpa only [agree.edecr] using step.off.noHalt.edecr

/-- Compute the read-set separation for a concrete generated register write.
The observation equalities check the fields read directly by the cycle. -/
macro "msr_phase_projections" : tactic => `(tactic| first |
  constructor
  · intro loc member
    simp only [FlagQuery.branchReads, regimeReads, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at member
    refine Eq.trans ?_ (LocAlg.copy_self loc _)
    rcases member with atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc | atLoc <;> subst loc <;> rfl
  all_goals skip)

macro "msr_phase_write" : tactic => `(tactic| (msr_phase_projections <;> rfl))

end IsaWitness.Std.UserView
end
