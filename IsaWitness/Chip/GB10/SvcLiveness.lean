/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Std.Forms.System.Svc
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcCallEntry
public import IsaWitness.Std.UserView.Decode.Handoff.Internal.SvcTrapEntry
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private theorem svc_report_taken (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (target : BitVec 2) (levels : target = EL1 ∨ target = EL2)
    (enabled : target = EL2 → (el2Enabled s).1 = true) (ret : BitVec 64)
    (record : ExceptionRecord) (kind : record.exceptype = .Exception_SupervisorCall)
    (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record ret 0 before =
      .error (.User (.Error_ExceptionTaken ())) final := by
  have ctx := exceptionEntry_ctx_of_halted s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme)
    (gb10_no_tme matched) target levels enabled
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have latch : ThisInstrA64 before.regs := same.1 ▸ encoding
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro ((entryLivenessKind_iff _).2 (.inl (.inl kind)))
      (fun _ => latch.not_t16) noPa
  exact takeException_el0_taken target record ret 0 before ctx beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched) recordReady

private theorem svc_call_taken (imm : BitVec 16) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ns : NonSecureCycle s.regs) (ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    ∃ final, AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    svc_handoff_with_record imm s user encoding ns ss
  let enabled := (el2Enabled s).1
  let tge := (Register.HCR_EL2.get s.regs).getLsbD 27
  have levels : undefTarget enabled tge = EL1 ∨ undefTarget enabled tge = EL2 := by
    rw [undefTarget_eq]
    split <;> simp
  obtain ⟨final, taken⟩ := svc_report_taken s before same user halted quiet encoding matched _
    levels (undefTarget_el2 enabled tge) (s.regs._PC + 4) record kind noPa
  exact ⟨final, routed.trans taken⟩

private theorem svc_trap_outcome (imm : BitVec 16) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, (AArch64_CheckForSVCTrap imm s = .ok () final ∧ Drive.Same s final) ∨
      AArch64_CheckForSVCTrap imm s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨next, before, outcome, same, routed⟩ := svcTrap_handoff imm s user
  rcases (trapOutcome_iff s next).1 outcome with rfl | ⟨enabled, record, kind, noPa, rfl⟩
  · exact ⟨before, Or.inl ⟨routed, same⟩⟩
  · obtain ⟨final, taken⟩ := svc_report_taken s before same user halted quiet encoding matched EL2
      (Or.inr rfl) (fun _ => enabled) s.regs._PC record kind noPa
    have exactResult : ((AArch64_TakeException EL2 record s.regs._PC 0) >>= fun _ => pure ()) before =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [bind, EStateM.bind, taken]
    exact ⟨final, Or.inr (routed.trans exactResult)⟩

private theorem svc_execute_taken (imm : BitVec 16) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ns : NonSecureCycle s.regs) (ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc imm s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨next, ⟨ordinary, same⟩ | trapped⟩ :=
    svc_trap_outcome imm s user halted quiet encoding matched
  · obtain ⟨final, taken⟩ := svc_call_taken imm next (userCtx_congr user same.1)
      (same.1 ▸ halted) (by unfold CatchQuiet at *; rwa [same.1])
      (same.1 ▸ encoding) (same.1 ▸ matched) (same.1 ▸ ns) (same.1 ▸ ss)
    have result : EStateM.bind (AArch64_CheckForSVCTrap imm) (fun _ => AArch64_CallSupervisor imm) s =
        .error (.User (.Error_ExceptionTaken ())) final := by
      simp only [EStateM.bind, ordinary, taken]
    exact ⟨final, result⟩
  · have result : EStateM.bind (AArch64_CheckForSVCTrap imm) (fun _ => AArch64_CallSupervisor imm) s =
        .error (.User (.Error_ExceptionTaken ())) next := by
      simp only [EStateM.bind, trapped]
    exact ⟨next, result⟩

open Forms.System.Svc

private def svcBody (x : Fields) : SailM Unit :=
  execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16

private theorem svcBody_decode : BtiStep.DecodeEq encode svcBody form.seeIndex [] := decode_eq

private theorem svcBody_outcome (x : Fields) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ns : NonSecureCycle s.regs) (ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1) :
    NoME (svcBody x) s ∧ NoSee (svcBody x s) ∧ AvoidsSErrorAt (svcBody x) s := by
  obtain ⟨final, taken⟩ := svc_execute_taken x.imm16 s user halted quiet encoding matched ns ss
  have result : svcBody x s = .error (.User (.Error_ExceptionTaken ())) final := taken
  refine ⟨noME_iff.2 ?_, by rw [result]; rfl, ?_⟩
  · intro e t failed
    rw [result] at failed
    cases failed
    exact ⟨_, rfl⟩
  · intro e t failed
    rw [result] at failed
    cases failed

/-- The exact SVC decoder on GB10 closes both supervisor-call routes and the
decoder's branch-target exception. The actual instruction latch sets the
architectural return distance on the ordinary call. -/
theorem gb10_svc_decodeOutcomes {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (ns : NonSecureCycle s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64el0, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64el0, pmu⟩
  have halted : haltedAt after.regs = false :=
    (show haltedAt s.regs = false from haltedAt_of_off off)
  have quiet : CatchQuiet after := catchQuiet_of_off s s off (same_refl' s)
  have latch : ThisInstrA64 after.regs := (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding))
  have afterMatches : MatchesChipFull gb10 after.regs := matched
  have afterNs : NonSecureCycle after.regs := ns
  have checked := svcBody_outcome x after user halted quiet latch afterMatches afterNs off.mdscr.1
  have bti := (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
  have ordinary := (show NoME (svcBody x) after ∧ NoSee (svcBody x after) from ⟨checked.1, checked.2.1⟩)
  have noMe : NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
    noME_a64_bti svcBody_decode x s ready off ordinary bti
  refine ⟨noMe, fun btt => ?_⟩
  apply noSError_a64_bti_at (body := svcBody) (sites := []) x s ready off btt
    (svcBody_decode real x s.regs._PC.toNat s (BtiStep.ready_see form s ready))
  exact fun _ => ⟨checked.2.2, checked.2.1⟩

end IsaWitness.Chip.GB10
end
