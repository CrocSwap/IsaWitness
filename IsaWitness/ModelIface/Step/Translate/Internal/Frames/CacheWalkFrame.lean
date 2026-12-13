/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

namespace IsaWitness.Std.UserView.Decode.CacheWalk

/-- The only registers that the full translation walk can change, including on model errors. -/
def walkWrites : Footprint :=
  [.bBitVec_32 .GICC_CTLR, .bBool .InGuardedPage, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS,
   .bInt .__num_ctx_breakpoints, .bOption_InterruptID .__GIC_Active, .bOption_InterruptID
       .__GIC_Pending]

def walkSnapshot (s : State) : Regs := Footprint.restore walkWrites default s.regs

theorem patch_actual {s t : State} (h : walkSnapshot t = walkSnapshot s) :
    Footprint.restore walkWrites t.regs s.regs = t.regs := by
  have pw : walkWrites.Pairwise (fun l r => IsaWitness.Std.UserView.LocAlg.overlap l r = false) :=
    by decide
  unfold walkSnapshot at h
  rw [← Exception.restore_restore walkWrites pw t.regs default s.regs, ← h,
    Exception.restore_restore walkWrites pw, Exception.restore_self]

end IsaWitness.Std.UserView.Decode.CacheWalk
