/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ControlBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The direct and indirect branch catalogue excludes model errors under the same BTI and GCS
    conditions. -/
theorem branchInstructionForms_noModelError {context : State → Prop}
    (bti : BranchBtiScope context) (gcsOff : ∀ s, context s → featureAt s.regs .FEAT_GCS = false) :
    ∀ row ∈ branchInstructionForms bti gcsOff, row.NoModelError := by
  unfold branchInstructionForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact b_noME (real := real) x s ready off
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact bl_noME (real := real) x s ready off (gcsOff s configured)
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact bcond_noME (real := real) x s ready off
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact cbz_noME (real := real) x s ready off
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact (cbnz_decodeOutcomes (real := real) x s ready off).1
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact (tbz_decodeOutcomes (real := real) x s ready off).1
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact (tbnz_decodeOutcomes (real := real) x s ready off).1
      (bti [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact (br_decodeOutcomes (real := real) x s ready off).1
      (bti [4007] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact (blr_decodeOutcomes (real := real) x s ready off (gcsOff s configured)).1
      (bti [4005] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact ret_noME (real := real) x s ready off (gcsOff s configured)
      (bti [4009] s ready off latch configured)) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
