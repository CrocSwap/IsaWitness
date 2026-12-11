/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SvcLiveness
public import IsaWitness.Chip.GB10.ReleaseDecodeOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Chip.GB10.SvcLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System.Svc
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

private theorem svc_report_ready (s before : State) (same : Drive.Same s before)
    (phase : CycleExecReady s) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (target : BitVec 2) (levels : target = EL1 ∨ target = EL2)
    (enabled : target = EL2 → (el2Enabled s).1 = true) (ret : BitVec 64)
    (record : ExceptionRecord) (kind : record.exceptype = .Exception_SupervisorCall)
    (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record ret 0 before =
      .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  have ctx := exceptionEntry_ctx_of_halted s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme)
    (gb10_no_tme matched) target levels enabled
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have latch : ThisInstrA64 before.regs := same.1 ▸ encoding
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2 (.inl (.inl kind)))
      (fun _ => latch.not_t16) noPa
  obtain ⟨final, taken⟩ := takeException_el0_taken target record ret 0 before ctx beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched) recordReady
  have receipt := ((Iesb.takeException_observed target record ret 0 before ctx beforeQuiet).2
    (.Error_ExceptionTaken ()) final taken).2
  have route : target = EL2 → ∃ u, EL2Enabled () before = .ok true u := by
    intro at2
    have eq := el2Enabled_congr s before same.1 user.noAArch32Above.2.2
    have actual := el2Enabled_run before
    rw [eq, enabled at2] at actual
    exact ⟨_, actual⟩
  exact ⟨final, taken, entry_epilogue_of_exec (cycleExecReady_sameRegs same.1 phase) receipt levels route⟩

private theorem svc_call_ready (imm : BitVec 16) (s : State)
    (phase : CycleExecReady s) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ns : NonSecureCycle s.regs) (ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    ∃ final, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    svc_handoff_with_record imm s user encoding ns ss
  let enabled := (el2Enabled s).1
  let tge := (Register.HCR_EL2.get s.regs).getLsbD 27
  have levels : undefTarget enabled tge = EL1 ∨ undefTarget enabled tge = EL2 := by
    rw [undefTarget_eq]
    split <;> simp
  obtain ⟨final, taken, ended⟩ := svc_report_ready s before same phase user halted quiet encoding matched _
    levels (undefTarget_el2 enabled tge) (s.regs._PC + 4) record kind noPa
  exact ⟨final, routed.trans taken, ended⟩

private theorem svc_trap_ready (imm : BitVec 16) (s : State)
    (phase : CycleExecReady s) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, (AArch64_CheckForSVCTrap imm s = .ok () final ∧ Drive.Same s final) ∨
      AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  obtain ⟨next, before, outcome, same, routed⟩ := svcTrap_handoff imm s user
  rcases (trapOutcome_iff s next).1 outcome with rfl | ⟨enabled, record, kind, noPa, rfl⟩
  · exact ⟨before, Or.inl ⟨routed, same⟩⟩
  · obtain ⟨final, taken, ended⟩ := svc_report_ready s before same phase user halted quiet encoding matched EL2
      (Or.inr rfl) (fun _ => enabled) s.regs._PC record kind noPa
    have exactResult : ((AArch64_TakeException EL2 record s.regs._PC 0) >>= fun _ => pure ()) before =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [bind, EStateM.bind, taken]
    exact ⟨final, Or.inr ⟨routed.trans exactResult, ended⟩⟩

private theorem svc_execute_ready (imm : BitVec 16) (s : State)
    (phase : CycleExecReady s) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ns : NonSecureCycle s.regs) (ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc imm s =
      .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  obtain ⟨next, ⟨ordinary, same⟩ | ⟨trapped, ended⟩⟩ :=
    svc_trap_ready imm s phase user halted quiet encoding matched
  · obtain ⟨final, taken, ended⟩ := svc_call_ready imm next (cycleExecReady_sameRegs same.1 phase) (userCtx_congr user same.1)
      (same.1 ▸ halted) (by unfold CatchQuiet at *; rwa [same.1])
      (same.1 ▸ encoding) (same.1 ▸ matched) (same.1 ▸ ns) (same.1 ▸ ss)
    have result : EStateM.bind (AArch64_CheckForSVCTrap imm) (fun _ => AArch64_CallSupervisor imm) s =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [EStateM.bind, ordinary, taken]
    exact ⟨final, result, ended⟩
  · have result : EStateM.bind (AArch64_CheckForSVCTrap imm) (fun _ => AArch64_CallSupervisor imm) s =
        .error (.User (.Error_ExceptionTaken ())) next := by
      simp only [EStateM.bind, trapped]
    exact ⟨next, result, ended⟩

/-- The actual SVC latch takes either the execution or end-of-decode exception
and leaves a state ready for the cycle epilogue. -/
theorem gb10_svc_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : encode x = Register.«__ThisInstr».get s.regs) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) := by
  dsimp only
  rw [← word]
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have afterPhase : CycleExecReady after := cycleExecReady_see s form.seeIndex phase
  obtain ⟨step, security⟩ := (cycleExecReady_iff after).1 afterPhase
  obtain ⟨before, ns⟩ := (cycleExecReady_iff s).1 phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have matched : MatchesChipFull gb10 after.regs := chip
  obtain ⟨final, taken, ended⟩ := svc_execute_ready x.imm16 after afterPhase step.user
    (haltedAt_of_off step.off) (catchQuiet_of_off after after step.off (same_refl' after))
    enc matched security step.off.mdscr.1
  have exactBody : svcBody x after = .error (.User (.Error_ExceptionTaken ())) final := taken
  have ordinary := cycleDecodeOutcome_of_taken
    (I := fun t => CycleExecReady t ∧ Extra t) exactBody ended
  exact ⟨(gb10_svc_decodeOutcomes (real := real) x s ready before.off latch chip ns).2 before.btt,
    gb10_cycleOutcome_of_bti svcBody_decode x s ready before.off latch chip afterPhase ordinary.2⟩

end IsaWitness.Chip.GB10
end
