/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadWrapperPhase
public import IsaWitness.Chip.GB10.ReleaseSystemDecoderOutcome
public import IsaWitness.Chip.GB10.ReleaseDischargeWitnessState
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip.GB10.MrsKnownKeyOutcome
import all IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem mrsPayload_phase (x : Mrs.Fields) (s : State) (active : MsrPhase.Active s) :
    CycleOutcomeReady CycleExecReady CycleEpilogueReady (Mrs.execute x s) := by
  have h := MsrPhase.mrsExecute_phase x s active
  cases ran : Mrs.execute x s with
  | ok v t => rw [ran] at h; exact MsrPhase.Active.phase h
  | error err t =>
    rw [ran] at h
    cases err with
    | User err =>
      by_cases yes : IsExceptionTaken err
      · simpa only [CycleOutcomeReady, yes, ite_true] using h
      · simp only [CycleOutcomeReady, yes] at h ⊢
        exact h.phase
    | _ => exact MsrPhase.Active.phase h

private theorem mrsVheSee (s : State) (shape : VheWitnessShape s) :
    VheWitnessShape { s with regs := Register.SEE.set Mrs.form.seeIndex s.regs } := by
  obtain ⟨hw, hc, tc, sc, ma, scr⟩ := shape
  obtain ⟨core, m, imp, pa, pmu, dbg, zero⟩ := hw
  exact ⟨⟨core, m, imp, pa, pmu, dbg, zero⟩, hc, tc, sc, ma, scr⟩

/-- Combine the complete MRS phase proof with the classifier at the actual post-SEE state. -/
theorem gb10_mrs_selected_of_clean {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (clean : let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
      AvoidsSErrorAt (Mrs.execute x) after ∧ NoSee (Mrs.execute x after)) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  apply gb10_mrs_decoderOutcome_of_execute x s ready phase encoding shape.hardware.full
  refine ⟨clean.1, clean.2, mrsPayload_phase x _ (MsrPhase.Active.of_vhe ?_ ?_ (mrsVheSee s shape))⟩
  · exact cycleExecReady_see s Mrs.form.seeIndex phase
  · exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)

/-- The complete wrapper phase is instantiated for every selector and register on the VHE fixture. -/
theorem gb10_mrs_all_vhe_phase (x : Mrs.Fields) :
    CycleOutcomeReady CycleExecReady CycleEpilogueReady (Mrs.execute x (vheWitness (-1))) := by
  have d := gb10_vhe_discharge_state (s := vheWitness (-1)) rfl
  exact mrsPayload_phase x _ (MsrPhase.Active.of_vhe d.execution vheWitness_thisInstrA64 d.vhe)

/-- A successful NZCV read on the release VHE fixture uses the full decoder adapter for any Rt. -/
theorem gb10_mrsNzcv_vhe_outcome {real : Type} [SailReal real] (rt : BitVec 5) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode ⟨1,3,4,2,0,rt⟩)) (vheWitness (-1)) := by
  let x : Mrs.Fields := ⟨1,3,4,2,0,rt⟩
  let s := vheWitness (-1)
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have d := gb10_vhe_discharge_state (s := s) rfl
  apply gb10_mrs_selected_of_clean x s (d.form Mrs.form (by decide) (by intro k h; cases h))
    d.execution vheWitness_thisInstrA64 d.vhe
  have selected : Mrs.selector x = UserSysReg.nzcv.key :=
    (by decide : Mrs.selector ⟨1,3,4,2,0,0⟩ = UserSysReg.nzcv.key)
  have raw : DecoderOutcome (UserSysReg.nzcv.access rt true) after :=
    (selectedRead_ready .nzcv rt after (cycleExecReady_see s Mrs.form.seeIndex d.execution)
      (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 vheWitness_thisInstrA64))
      (mrsVheSee s d.vhe).hardware.full).checked
  have actual : UserSysReg.nzcv.access x.rt true after = Mrs.execute x after := by
    rw [← Mrs.keyed_access .nzcv x selected]
    exact Regime.bind_okS (gb10_mrs_access_run x after (mrsVheSee s d.vhe).hardware.full)
  have payload : DecoderOutcome (Mrs.execute x) after := decoderOutcome_of_eq actual.symm raw
  exact ⟨payload.1, payload.2.1⟩

end IsaWitness.Chip.GB10
end
