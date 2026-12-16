/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect

/-!
# `Release.Export.TwoRunStepWitness`: the branch step relation is inhabited (D1634)

Non-vacuity of the step relation of `TwoRunBranchGcs.b_twoRunG` and
`TwoRunWitness.b_twoRunBr_witness`: for every encoding and PC there is a state that is
`UserReady` for B and satisfies `GcsInv` (hence `BrInv`), from which `__DecodeA64` returns `.ok`.
The state is `wState`: EL0 AArch64, the inventory's ready configuration with SPE, BRBE and GCS not
implemented (the configuration premise the invariant names).
-/

public section
namespace IsaWitness.Release.Export.TwoRunStepWitness
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.FormsStepBranchDirect
set_option autoImplicit false

export IsaWitness.Forms.TwoRun (wState wState_ready wState_gcsInv quietOkForm_ok)

/-- The B step relation, under `GcsInv`, is inhabited at every encoding and PC. -/
theorem b_step_inhabited (real : Type) [SailReal real] (x : Forms.Branch.B.data.Fields)
    (pc : Int) :
    ∃ s t, UserReady Forms.Branch.B.form s ∧ GcsInv s.regs ∧
      (__DecodeA64 (real := real) pc (Forms.Branch.B.data.encode x) : SailM Unit) s =
        .ok () t := by
  obtain ⟨t, ht⟩ := quietOkForm_ok _ _ rfl rfl step_b_data (by decide)
    (quietOk_btiCases (fun _ h => h) _ _ _ (quietOk_B (fun _ h => h))) real x pc wState
    (wState_ready _ (by decide) rfl) wState_gcsInv
  exact ⟨wState, t, wState_ready _ (by decide) rfl, wState_gcsInv, ht⟩

end IsaWitness.Release.Export.TwoRunStepWitness
