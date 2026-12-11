/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrImmediateLiveness
public import IsaWitness.Chip.GB10.SystemEndOfDecode
import IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetryProofs
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.Retry
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
open Forms.System.MsrImmediate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private def RetryOutcome (result : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  ∃ final, result = .ok () final ∨
    result = .error (.User (.Error_Undefined ())) final ∨
    result = .error (.User (.Error_ExceptionTaken ())) final

private theorem retryOutcomes {action : SailM Unit} {s : State}
    (valid : RetryOutcome (action s)) : NoME action s ∧ AvoidsSErrorAt action s := by
  obtain ⟨final, normal | undefined | taken⟩ := valid
  · exact ⟨noME_of_ok normal, avoidsSErrorOfOk normal⟩
  all_goals
    refine ⟨noME_iff.2 ?_, ?_⟩
    · intro err t failed
      first | rw [undefined] at failed | rw [taken] at failed
      cases failed
      exact ⟨_, rfl⟩
    · intro iesb t failed
      first | rw [undefined] at failed | rw [taken] at failed
      cases failed

private theorem afterEod_outcomes (rest : SailM Unit) (s : State) (user : Debug.UserCtx s)
    (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ordinary : RetryOutcome (rest s)) :
    RetryOutcome (EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => rest) s) := by
  rcases gb10_systemEndOfDecode_outcomes s user running quiet encoding matched with ran | ⟨final, taken⟩
  · simpa only [EStateM.bind, ran] using ordinary
  · exact ⟨final, Or.inr (Or.inr (by simp only [EStateM.bind, taken]))⟩

private theorem xaflag_outcomes (s : State) (user : Debug.UserCtx s)
    (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RetryOutcome (decode_xaflag_aarch64_instrs_integer_flags_xaflag 0#4 s) := by
  unfold decode_xaflag_aarch64_instrs_integer_flags_xaflag
  simp only [HaveFlagFormatExt, feature_run, bind, EStateM.bind]
  cases h : featureAt s.regs .FEAT_FlagM2
  · simpa only [h, Bool.not_false, ↓reduceIte, EStateM.bind] using
      afterEod_outcomes (sailThrow (.Error_Undefined ())) s user running quiet encoding matched
        ⟨s, Or.inr (Or.inl rfl)⟩
  · have normal : RetryOutcome (execute_aarch64_instrs_integer_flags_xaflag () s) :=
      ⟨_, Or.inl rfl⟩
    simpa only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, EStateM.bind] using
      afterEod_outcomes (execute_aarch64_instrs_integer_flags_xaflag ()) s user running quiet encoding matched normal

private theorem msrImmediate_retryOutcomes {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) {alias : String} (selected : routingError x = some alias) :
    RetryOutcome ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  let retry : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      .error (.User (.Error_See alias)) retry := by
    rw [decode_eq real x _ s ready]
    simp only [routedBody, selected]
    rfl
  have running : haltedAt retry.regs = false := (show haltedAt s.regs = false from haltedAt_of_off off)
  have see : Register.SEE.get retry.regs = 703 := rfl
  rw [decodeExecute_eq_of_see (encode x) s retry off alias dispatch, executeA64_whenNotHalted _ _ running]
  have selector : x.op1 = 0#3 ∧ (x.op2 = 0#3 ∨ x.op2 = 1#3 ∨ x.op2 = 2#3) := by
    unfold routingError at selected
    split at selected
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inl h.2⟩
    · split at selected
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inr (Or.inl h.2)⟩
      · split at selected
        · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, Or.inr (Or.inr h.2)⟩
        · cases selected
  obtain ⟨el0, a64, no32, sec, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
  rcases x with ⟨⟨op1, crm, op2⟩, _, _⟩
  obtain ⟨rfl, hop2⟩ := selector
  by_cases xaf : op2 = 1#3 ∧ crm = 0#4
  · rcases xaf with ⟨rfl, rfl⟩
    rw [encode, retry_msr_xaflag _ retry see]
    let after : State := {retry with regs := Register.SEE.set 1030 retry.regs}
    have user : Debug.UserCtx after := ⟨el0, a64, no32, sec, aa64, pmu⟩
    exact xaflag_outcomes after user (show haltedAt s.regs = false from haltedAt_of_off off)
      (catchQuiet_of_off s s off (same_refl' s)) (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched
  · rw [encode, retry_msr_unalloc _ retry op2 crm hop2 xaf see]
    have user : Debug.UserCtx retry := ⟨el0, a64, no32, sec, aa64, pmu⟩
    exact afterEod_outcomes (sailThrow (.Error_Undefined ())) retry user running
      (catchQuiet_of_off s s off (same_refl' s)) (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched ⟨retry, Or.inr (Or.inl rfl)⟩

/-- All selectors of the actual MSR immediate decoder, including its
architectural PSTATE writes and the exact single retries. -/
theorem gb10_msrImmediate_decodeOutcomes {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  cases route : routingError x with
  | none => exact gb10_msrImmediate_pstateOutcomes x s ready off encoding matched route
  | some alias =>
    have checked := retryOutcomes (msrImmediate_retryOutcomes (real := real) x s ready off encoding matched route)
    exact ⟨checked.1, fun _ => checked.2⟩

end IsaWitness.Chip.GB10
end
