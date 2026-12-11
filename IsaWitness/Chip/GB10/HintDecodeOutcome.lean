/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.HintPacOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.HintWaitOutcome
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.WfxTrapEntry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.HintAliasRetry
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemControlNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.Forms.System.Hint

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.System
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 10000

private theorem gb10_waitTrap_outcome (event : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    WaitTrapOutcome event s.regs := by
  intro target t same route
  have cfgT : ReadyBtiStep.ExecutionConfig t.regs := same.symm ▸ cfg
  have higher : target ≠ EL0 := by rcases route with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  obtain ⟨_, before, ⟨record, actual, selected, kind, _, noPa, rfl⟩, frame, exactRoute⟩ :=
    wfxTrap_handoff event target t cfgT higher
  have levels : actual = EL1 ∨ actual = EL2 ∨ actual = EL3 := by
    rcases selected with ⟨h,_⟩ | rfl
    · exact .inr (.inl h)
    · rcases route with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  have enabled (at2 : actual = EL2) : (el2Enabled t).1 = true := by
    rw [← el2At_eq t cfgT]
    rcases selected with ⟨_,on⟩ | rfl
    · exact on
    · rcases route with impossible | ⟨_,on⟩ | ⟨impossible,_⟩
      · exact absurd (at2.symm.trans impossible) (by decide)
      · exact same.symm ▸ on
      · exact absurd (at2.symm.trans impossible) (by decide)
  obtain ⟨final, taken, ended⟩ := gb10_routedEntry_outcome actual record t before frame
    (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ encoding) (same.symm ▸ matched)
    levels enabled ((entryLivenessKind_iff _).2 (by simp [kind])) noPa
  exact ⟨final, exactRoute.trans taken, ended⟩

private theorem gb10_hintCall_ready (x : Hint.Fields) (op : SystemHintOp) (s : State)
    (selected : Hint.kind x.CRm x.op2 = .call op) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryBodyOutcome CycleExecReady ((Hint.callP op).run s) := by
  rw [← Hint.callP_run]
  rcases hint_call_kind selected with rfl | rfl | rfl
  · exact hintWfe_ready _ s cfg (featureAt_of_commonFeature (matchesChip_of_full matched) (by decide))
      (gb10_waitTrap_outcome true s cfg phase encoding matched) phase
  · exact hintWfi_ready _ s cfg (gb10_no_tme matched) (gb10_waitTrap_outcome false s cfg phase encoding matched) phase
  · exact .inl ⟨(), _, rfl, cycleExecReady_EventRegister s 1#1 phase⟩

/-- The full GB10 HINT decoder, including waits and PAC aliases retried at the observed SEE state. -/
theorem gb10_hint_selected {real : Type} [SailReal real] (x : Hint.Fields) (s : State)
    (ready : UserReady Hint.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Hint.encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (Hint.encode x) : SailM Unit) s) := by
  let bti := featureAt s.regs .FEAT_BTI
  let t := hintRetryState s
  have off := ((cycleExecReady_iff s).1 phase).1.off
  have live : CycleExecReady t := Decode.cycleExecReady_sameRegs
    (s := {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}) (t := t) rfl (cycleExecReady_see s Hint.form.seeIndex phase)
  have latch : ThisInstrA64 t.regs := thisInstrA64_iff.mpr ((thisInstrA64_iff (r := s.regs)).mp encoding)
  have chip : MatchesChipFull gb10 t.regs := shape.hardware.full
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ [4018]
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Hint.encode x) : SailM Unit) s =
      (Hint.body bti x).run t := Hint.decode_eq bti real x s.regs._PC.toNat s ready rfl
  have eod (p : Prog) (body : MemoryDecodeOutcome CycleExecReady (p.run t)) :
      MemoryDecodeOutcome CycleExecReady ((EodCases.eodW bti p).run t) :=
    eodProgram_memoryOutcome bti p t (fun _ _ => gb10_branchTargetException_outcome (pcBits t) t live latch chip) rfl
      (fun _ => body)
  have regular (body : MemoryDecodeOutcome CycleExecReady ((Hint.body bti x).run t)) :
      MemoryDecodeOutcome CycleExecReady ((__DecodeExecute (real := real) .__A64 (Hint.encode x) : SailM Unit) s) := by
    have decoded : MemoryDecodeOutcome CycleExecReady ((__DecodeA64 (real := real) s.regs._PC.toNat (Hint.encode x) : SailM Unit) s) :=
      dispatch ▸ body
    rw [decodeExecute_eq_of_noSee (Hint.encode x) s off (MemoryDecodeOutcome.checked (s := s) decoded).2.1]
    exact decoded
  have done := eod .done (.inl (.inl ⟨(), t, rfl, live⟩))
  have skipped := eod Hint.skipped (.inl (.inr ⟨t, rfl, exec_to_end live⟩))
  suffices actual : MemoryDecodeOutcome CycleExecReady ((__DecodeExecute (real := real) .__A64 (Hint.encode x) : SailM Unit) s) by
    have checked := actual.checked
    exact ⟨checked.1, checked.2.2⟩
  cases kind : Hint.kind x.CRm x.op2 with
  | nop => exact regular (by simpa only [Hint.body, kind] using done)
  | call op =>
    have call := eod (Hint.callP op) (.inl (gb10_hintCall_ready x op t kind cfg live latch chip))
    exact regular (by simpa only [Hint.body, kind] using call)
  | feat f =>
    apply regular
    cases present : featureAt t.regs f
    · simpa only [Hint.body, kind, Prog.run_test, present, Bool.false_eq_true, ite_false] using skipped
    · simpa only [Hint.body, kind, Prog.run_test, present, ite_true] using done
  | see name =>
    have exactSee : (__DecodeA64 (real := real) s.regs._PC.toNat (Hint.encode x) : SailM Unit) s =
        .error (.User (.Error_See name)) t := dispatch.trans (by simp only [Hint.body, kind, Prog.run_raise])
    rw [decodeExecute_eq_of_see (Hint.encode x) s t off name exactSee]
    exact gb10_hintRetry_ready x s ready phase encoding shape t1sz name kind
  | unalloc => exact regular (by simpa only [Hint.body, kind] using skipped)

end IsaWitness.Chip.GB10
end
