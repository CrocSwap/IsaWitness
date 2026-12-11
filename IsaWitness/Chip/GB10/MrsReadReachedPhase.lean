/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadDecoderPhase
import all IsaWitness.Chip.GB10.MrsReadDecoderPhase
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.SystemReadNoSee
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Forms.System.Registers

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 10000

/-- The real decoder either reaches the register operation at the post-SEE state or finishes the BTI exception entry. -/
theorem gb10_mrs_decode_cases {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
    let result := (__DecodeExecute (real := real) .__A64 (Mrs.encode x) : SailM Unit) s
    result = Mrs.execute x after ∨ ∃ t, result = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t := by
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  let body := fun x : Mrs.Fields => (do Mrs.access x; Mrs.execute x : SailM Unit)
  have dispatch := Mrs.decode_eq real x s.regs._PC.toNat s ready
  have debug := ((cycleExecReady_iff _).1 phase).1.off
  rcases decodeA64_bti_outcome_at (sites := []) (encode := Mrs.encode) (body := body) x s ready dispatch with ⟨_,out⟩ | ⟨_,_,out⟩
  · have emitted : body x after = Mrs.execute x after := Regime.bind_okS (gb10_mrs_access_run x after matched)
    have raw := out.trans emitted
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (Mrs.encode x) : SailM Unit) s) :=
      raw.symm ▸ (sysRegRead_noSee _ _ _ _ _ _ after)
    exact Or.inl ((decodeExecute_eq_of_noSee (Mrs.encode x) s debug clean).trans raw)
  · have afterPhase := cycleExecReady_see s Mrs.form.seeIndex phase
    have afterEncoding : ThisInstrA64 after.regs := thisInstrA64_iff.mpr ((thisInstrA64_iff (r := s.regs)).mp encoding)
    obtain ⟨t, taken, epilogue⟩ := gb10_branchTargetException_outcome (pcBits after) after afterPhase afterEncoding matched
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (Mrs.encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by
      rw [out]
      change EStateM.bind (AArch64_BranchTargetException (pcBits after)) _ after = _
      rw [EStateM.bind, taken]
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (Mrs.encode x) : SailM Unit) s) := by
      rw [raw]
      rfl
    exact Or.inr ⟨t, (decodeExecute_eq_of_noSee (Mrs.encode x) s debug clean).trans raw, epilogue⟩

/-- The full MRS decoder satisfies cycle readiness for all selectors without a register-handler classifier. -/
theorem gb10_mrs_decoder_phase {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (shape : VheWitnessShape s) :
    CycleOutcomeReady CycleExecReady CycleEpilogueReady
      ((__DecodeExecute (real := real) .__A64 (Mrs.encode x) : SailM Unit) s) := by
  rcases gb10_mrs_decode_cases (real := real) x s ready phase encoding shape.hardware.full with actual | ⟨t, actual, done⟩
  · rw [actual]
    exact mrsPayload_phase x _ (MsrPhase.Active.of_vhe (cycleExecReady_see s Mrs.form.seeIndex phase)
      (thisInstrA64_iff.mpr ((thisInstrA64_iff (r := s.regs)).mp encoding)) (mrsVheSee s shape))
  · exact (cycleDecodeOutcome_of_taken actual done).2.2

/-- On the reached ordinary path the MRS payload is the only remaining SError check. -/
theorem gb10_mrs_selected_of_avoidsSError {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (quiet : AvoidsSErrorAt (Mrs.execute x) {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s :=
  gb10_mrs_selected_of_clean x s ready phase encoding shape ⟨quiet, sysRegRead_noSee _ _ _ _ _ _ _⟩

end IsaWitness.Chip.GB10
end
