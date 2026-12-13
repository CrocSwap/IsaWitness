/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame
import IsaWitness.ModelIface.Step.DecodeEL0.CacheWalkReadiness
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryInterruptLevel
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

def fetchGuards (s : State) :=
  (entryLevelControls s, _get_EDSCR_Type_HDE (edscrB s.regs),
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs),
    Register.SPESampleInFlight.get s.regs)

private theorem fetchGuards_walkSnapshot (s : State) :
    fetchGuards {s with regs := walkSnapshot s} = fetchGuards s := by
  unfold walkSnapshot
  rw [← walkReg_eq]
  rfl

theorem fetchGuards_of_walkSnapshot {s t : State}
    (frame : walkSnapshot t = walkSnapshot s) : fetchGuards t = fetchGuards s := by
  rw [← fetchGuards_walkSnapshot t, ← fetchGuards_walkSnapshot s, frame]
  rfl


end IsaWitness.Std.Exception
end
