/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

source_projection_frame spePre_instruction : SPEPreExecution ()
  using (fun s : State => (s.regs.«__ThisInstrEnc», (Register.«__ThisInstr».get s.regs)))

/-- The actual setup phase records the fetched A64 encoding before decode.
The following SPE hook preserves that exact latch. -/
theorem userMid_instruction_of_ok (word : BitVec 32) {s t : State}
    (result : userMid .__A64 word s = .ok () t) :
    ThisInstrA64 t.regs ∧ (Register.«__ThisInstr».get t.regs) = word := by
  unfold userMid at result
  obtain ⟨_, _, _, afterEmulator⟩ := bind_ok result
  obtain ⟨_, _, _, afterPmu⟩ := bind_ok afterEmulator
  obtain ⟨_, _, _, afterBranch⟩ := bind_ok afterPmu
  obtain ⟨_, _, _, afterMonitor⟩ := bind_ok afterBranch
  obtain ⟨condition, _, _, afterCondition⟩ := bind_ok afterMonitor
  obtain ⟨_, beforeSpe, details, spe⟩ := bind_ok afterCondition
  have latch := spePre_instruction beforeSpe
  rw [spe] at latch
  change (t.regs.«__ThisInstrEnc», (Register.«__ThisInstr».get t.regs)) =
    (beforeSpe.regs.«__ThisInstrEnc», (Register.«__ThisInstr».get beforeSpe.regs)) at latch
  have recorded : (Register.«__ThisInstr».get beforeSpe.regs) = word := by
    simp only [__SetThisInstrDetails, bind, EStateM.bind, writeReg] at details
    cases details
    rfl
  exact ⟨thisInstrA64_iff.2 ((congrArg Prod.fst latch).trans
    (thisInstrA64_iff.1 (setThisInstrDetails_a64 word condition details))),
    (congrArg Prod.snd latch).trans recorded⟩

theorem userMid_a64_of_ok (word : BitVec 32) {s t : State}
    (result : userMid .__A64 word s = .ok () t) : ThisInstrA64 t.regs :=
  (userMid_instruction_of_ok word result).1

end IsaWitness.Std.UserView
end
