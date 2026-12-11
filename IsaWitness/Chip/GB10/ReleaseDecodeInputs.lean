/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.UserView.ReleaseSetupFrame
public import IsaWitness.Chip.GB10.ReleaseDischargeState
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.Arch.Fetch.FetchStmt
import all IsaWitness.Chip
import all IsaWitness.Chip.Readiness
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.ReleaseDischargeState

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem setupCensus {r u : Regs} (hw : MatchesChipCensus gb10 r)
    (kept : ∀ (p : Regs → Prop), SetupStable p → p r → p u) : MatchesChipCensus gb10 u := by
  obtain ⟨pe, ident, imp, raw⟩ := hw
  refine ⟨pe, kept _ (show SetupStable (CoreMatches (gb10.core pe)) by constructor <;> intros <;> rfl) ident,
    kept _ (show SetupStable (CoreMatchesImpdef (gb10.core pe)) by constructor <;> intros <;> rfl) imp, ?_⟩
  refine ⟨fun width known => ?_, fun counts known => ?_, fun counts known => ?_, fun bs known => ?_⟩
  · exact kept (fun a => Register.__supported_pa_size.get a = (width : Int))
      (by constructor <;> intros <;> rfl) (raw.paBits width known)
  · obtain ⟨count, found, value⟩ := raw.pmuCounters counts known
    exact ⟨count, found, kept (fun a => Register.NUM_PMU_COUNTERS.get a = (count : Int))
      (by constructor <;> intros <;> rfl) value⟩
  · exact kept counts.Matches (by constructor <;> intros <;> rfl) (raw.debugResources counts known)
  · exact kept (fun a => _get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get a) = bs)
      (by constructor <;> intros <;> rfl) (raw.zeroBlock bs known)

/-- System-register outcome rows can use the original PE census and the measured
VHE controls at the decoder reached by the actual instruction fetch and setup. -/
theorem gb10_setup_vhe {s t decoder : State} {word : BitVec 32}
    (shape : VheWitnessShape s) (step : StepReady s) (scope : FetchScope s)
    (view : fetchWord? s s.regs._PC = some word)
    (got : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,word) t)
    (mid : userMid .__A64 word t = .ok () decoder) : VheWitnessShape decoder := by
  have kept (p : Regs → Prop) (stable : SetupStable p) (holds : p s.regs) : p decoder.regs :=
    (fetchMid_stable stable s word step scope view got mid).symm ▸ holds
  refine ⟨setupCensus shape.hardware kept, ?_, ?_, ?_, ?_, ?_⟩
  · exact kept (fun a => Register.HCR_EL2.get a = vheHcr) (by constructor <;> intros <;> rfl) shape.hcr
  · exact kept (fun a => vheTcrMask.holds (Register.TCR_EL2.get a)) (by constructor <;> intros <;> rfl) shape.tcr
  · exact kept (fun a => vheSctlrMask.holds (Register.SCTLR_EL2.get a)) (by constructor <;> intros <;> rfl) shape.sctlr
  · exact kept (fun a => Register.MAIR_EL2.get a = vheMair) (by constructor <;> intros <;> rfl) shape.mair
  · intro bits known
    exact kept (fun a => bits.holds (Register.SCR_EL3.get a)) (by constructor <;> intros <;> rfl) (shape.scr bits known)

/-- The selected instruction's actual fetch and setup preserve the same PE's
identification, census, MAIR programming, and SEE value into the decoder. -/
theorem gb10_setup_inputs {s t decoder : State} {word : BitVec 32}
    (matched : MatchesChipFull gb10 s.regs) (sample : ReleasePeCensus s)
    (host : ReleaseVheControls s) (d : ReleaseStateDischarge s)
    (scope : FetchScope s) (view : fetchWord? s s.regs._PC = some word)
    (got : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64,word) t)
    (mid : userMid .__A64 word t = .ok () decoder) :
    MatchesChipFull gb10 decoder.regs ∧ L1Discharge decoder ∧
      Register.SEE.get decoder.regs = Register.SEE.get s.regs := by
  have frame {α : Sort _} (p : Regs → α) (h : SetupStable p) : p decoder.regs = p s.regs :=
    fetchMid_stable h s word d.step scope view got mid
  have prop (p : Regs → Prop) (h : SetupStable p) (holds : p s.regs) : p decoder.regs :=
    (frame p h).symm ▸ holds
  have hardware := setupCensus (sample.matches matched) prop
  have mairD := prop MairEncodingsWellFormed (by constructor <;> intros <;> rfl) host.mairReady
  exact ⟨hardware.full, gb10_discharges_L1 hardware mairD, frame _ (show SetupStable Register.SEE.get by constructor <;> intros <;> rfl)⟩

end IsaWitness.Chip.GB10
end
