/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrRegisterDecode
import all IsaWitness.Chip.GB10.MrsReadClassifierContext
import all IsaWitness.Chip.GB10.MrsReadDecoderPhase
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip.Readiness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem seeShape (s : State) (tag : Int) (shape : VheWitnessShape s) :
    VheWitnessShape {s with regs := Register.SEE.set tag s.regs} := by
  obtain ⟨hw, hc, tc, sc, ma, scr⟩ := shape
  obtain ⟨core, m, imp, pa, pmu, dbg, zero⟩ := hw
  exact ⟨⟨core, m, imp, pa, pmu, dbg, zero⟩, hc, tc, sc, ma, scr⟩

private theorem clockState (s : State) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    let t := {s with regs := Register.__clock_divider.set 63 s.regs}
    CycleExecReady t ∧ ThisInstrA64 t.regs ∧ VheWitnessShape t := by
  dsimp only
  refine ⟨cycleExecReady_of_msrPhaseAgreement (by msr_phase_write) phase,
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch), ?_⟩
  obtain ⟨hw, hc, tc, sc, ma, scr⟩ := shape
  obtain ⟨core, m, imp, pa, pmu, dbg, zero⟩ := hw
  exact ⟨⟨core, m, imp, pa, pmu, dbg, zero⟩, hc, tc, sc, ma, scr⟩

private theorem gprState (s : State) (n : Nat) (value : BitVec 64) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s) :
    let t := {s with regs := setGprRegs n value s.regs}
    CycleExecReady t ∧ ThisInstrA64 t.regs ∧ VheWitnessShape t := by
  dsimp only
  obtain ⟨hw, hc, tc, sc, ma, scr⟩ := shape
  obtain ⟨core, m, imp, pa, pmu, dbg, zero⟩ := hw
  unfold setGprRegs
  split <;> exact ⟨cycleExecReady_of_msrPhaseAgreement (by msr_phase_write) phase,
    thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch),
    ⟨⟨core, m, imp, pa, pmu, dbg, zero⟩, hc, tc, sc, ma, scr⟩⟩

private theorem writeContext (x : Msr.Fields) (base : State) (phase : CycleExecReady base)
    (latch : ThisInstrA64 base.regs) (shape : VheWitnessShape base) : SysEl0WriteCtx x.rt base.regs := by
  intro r reached
  let invariant := fun regs : Regs =>
    let t := {base with regs}
    CycleExecReady t ∧ ThisInstrA64 regs ∧ VheWitnessShape t
  have kept : invariant r := WriteReach.ind (P := invariant)
    ⟨phase, latch, shape⟩
    (fun _ live => clockState _ live.1 live.2.1 live.2.2)
    (fun value _ live => gprState _ x.rt.toNat value live.1 live.2.1 live.2.2) reached
  obtain ⟨ready, enc, matched⟩ := kept
  have user := ((cycleExecReady_iff _).1 ready).1.user
  exact ⟨gb10_mrs_classifier_context _ ready enc matched, user.noAArch32Above, user.aa64el0⟩

/-- Full-selector MSR register is model-error-free through the actual decoder at
the GB10 VHE instruction latch. -/
theorem gb10_msrRegister_release_noME {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    NoME (__DecodeExecute (real := real) .__A64 (Msr.encode x)) s := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have current := cycleExecReady_see s Msr.form.seeIndex phase
  have encoding : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have atAfter := seeShape s Msr.form.seeIndex shape
  have user : Debug.UserCtx after := by
    obtain ⟨el, width, upper, security, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el, width, upper, security, aa64, pmu⟩
  have fgt : featureAt after.regs .FEAT_FGT = true :=
    featureAt_of_commonFeature (matchesChip_of_full atAfter.hardware.full) (by decide)
  have checked := msr_execute_el0UserOK x after (writeContext x after current encoding atAfter) user fgt
  exact (gb10_msr_decodeOutcomes_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch
    shape.hardware.full ⟨noME_of_el0UserOK checked, noSee_of_el0UserOK checked, avoidsSError_of_el0UserOK checked⟩).1

end IsaWitness.Chip.GB10
end
