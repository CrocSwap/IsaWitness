/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemDecodeLiveness
import all IsaWitness.Chip.GB10.MrsReadClassifierContext
import all IsaWitness.Chip.GB10.MrsReadDecoderPhase
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeWrapper

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Raw MRS decoder liveness for all selectors at the measured GB10 VHE latch. -/
theorem gb10_mrsRegister_release_noME {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) :
    NoME (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  apply gb10_mrs_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
  have measured := mrsVheSee s shape
  have afterPhase := cycleExecReady_see s Mrs.form.seeIndex phase
  have context := gb10_mrs_classifier_context after afterPhase
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)) measured
  have fgt : featureAt after.regs .FEAT_FGT = true :=
    featureAt_of_commonFeature (matchesChip_of_full measured.hardware.full) (by decide)
  have user := ((cycleExecReady_iff after).1 afterPhase).1.user
  have checked := mrs_execute_el0UserOK x after context fgt user.noAArch32Above user.aa64el0
  exact ⟨noME_of_el0UserOK checked, noSee_of_el0UserOK checked⟩

end IsaWitness.Chip.GB10
end
