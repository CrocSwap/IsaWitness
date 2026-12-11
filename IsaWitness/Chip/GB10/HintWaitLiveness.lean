/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfeNoME
import IsaWitness.Std.UserView.Decode.Forms.Internal.HintWfiNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxWait
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry

public section

/-! GB10 event-wait and interrupt-wait outcomes at the actual HINT post-SEE state. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Chip
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

private theorem gb10_waitTrapEdge (event : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (running : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    WaitTrapEdge event s.regs := by
  intro el t same possible
  have tQuiet : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
  exact gb10_wfxTrap_taken event el t (same.symm ▸ cfg) (userCtx_congr user same)
    (same.symm ▸ running) tQuiet (same.symm ▸ encoding) (same.symm ▸ matched)
    (same.symm ▸ possible)

theorem gb10_hint_noME_of_retry {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (debug : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (retry : let t := hintRetryState s
      ∀ name, Hint.kind x.CRm x.op2 = .see name →
        NoME (ExecuteA64 (real := real) (Hint.encode x)) t) :
    NoME (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s := by
  apply gb10_hint_noME_of_wait_and_retry x s ready debug encoding matched ?_ retry
  let t := hintRetryState s
  change ∀ op, (op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI) →
    NoME (execute_aarch64_instrs_system_hints op) t ∧ NoSee (execute_aarch64_instrs_system_hints op t)
  have configuration : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ [4018]
  have user : Debug.UserCtx t := by
    obtain ⟨el, nrw, upper, sec, lower, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el, nrw, upper, sec, lower, pmu⟩
  have running : haltedAt t.regs = false := haltedAt_of_off (s := s) debug
  have quiet : CatchQuiet t := by
    have ordinary := catchQuiet_of_off s s debug ⟨rfl, rfl, rfl, rfl⟩
    unfold CatchQuiet at *
    exact ordinary
  have before := thisInstrA64_iff.mp encoding
  have after : t.regs.__ThisInstrEnc = s.regs.__ThisInstrEnc := rfl
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.mpr (by rw [after]; exact before)
  have chip : MatchesChipFull gb10 t.regs := matched
  have noTwed : featureAt t.regs .FEAT_TWED = false :=
    featureAt_of_commonFeature (matchesChip_of_full chip) (by decide)
  intro op selected
  rcases selected with rfl | rfl
  · exact hintWfe_noME _ t configuration noTwed
      (gb10_waitTrapEdge true t configuration user running quiet latch chip)
  · exact hintWfi_noME _ t configuration (gb10_no_tme chip)
      (gb10_waitTrapEdge false t configuration user running quiet latch chip)


end IsaWitness.Chip.GB10
end
