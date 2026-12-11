/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadDecoderPhase
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Chip.GB10.MsrKnownKeyLiveness
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.MrsReadDecoderPhase
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip.GB10.Readiness
import all IsaWitness.Chip.GB10
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Forms.System.Registers

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem mrsDebugCensus {r : Regs} (hardware : MatchesChipCensus gb10 r) : DebugResourcesWellFormed r := by
  have noDebug89 : featureAt r .FEAT_Debugv8p9 = false := featureAt_of_commonFeature (matchesChip_of_full hardware.full) (by decide)
  obtain ⟨i, _, _, model⟩ := hardware
  have hd : (gb10.core i).microarchitecture.debugResources = some ⟨6, 4, 2⟩ := by
    show (core i).microarchitecture.debugResources = _
    unfold core
    split <;> rfl
  have hc := model.debugResources _ hd
  have limit : debugCountLimit r = 16 := by simp [debugCountLimit, noDebug89]
  apply hc.wellFormed (by decide) (by simp [limit]) (by decide) (by simp [limit]) (by decide) (by decide)
  intro _
  change Register.__num_ctx_breakpoints.get r ≤ 2
  rcases hc.2.2 with e | e <;> rw [e] <;> decide

/-- The classifier's exact routed trap and raw debug and PMU conditions follow from the release data. -/
theorem gb10_mrs_classifier_context (s : State) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) : SysEl0Ctx s.regs := by
  have active := MsrPhase.Active.of_vhe phase encoding shape
  have user := ((cycleExecReady_iff s).1 phase).1.user
  refine ⟨user.el0, user.aarch64, featureAt_of_commonFeature (matchesChip_of_full active.hardware) (by decide),
    user.pmuCounters, mrsDebugCensus shape.hardware, ?_⟩
  intro target ec u same level kind
  have atU := active.same same
  obtain ⟨t, ran, _⟩ := gb10_msrSystemTrap_ready target ec u atU.phase atU.encoding atU.hardware level
    (fun _ => (el2Enabled_at_user u ((cycleExecReady_iff u).1 atU.phase).1.user).trans atU.enabled)
    (by rcases kind with rfl|rfl|rfl|rfl|rfl <;> decide)
  rw [ran]
  exact Or.inr rfl

/-- Apply a system-register classifier at the exact state passed to the MRS payload. -/
theorem gb10_mrs_selected_of_el0UserOK {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (classified : ∀ u, SysEl0Ctx u.regs → El0UserOK (Mrs.execute x u)) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  apply gb10_mrs_selected_of_clean x s ready phase encoding shape
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have c := gb10_mrs_classifier_context after (cycleExecReady_see s Mrs.form.seeIndex phase)
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) (mrsVheSee s shape)
  have h := classified after c
  exact ⟨avoidsSError_of_el0UserOK h, noSee_of_el0UserOK h⟩

end IsaWitness.Chip.GB10
end
