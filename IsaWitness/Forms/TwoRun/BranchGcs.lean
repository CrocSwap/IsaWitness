/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BranchQuiet

/-!
# `Forms.TwoRun.BranchGcs`: BL and RET under the GCS-off invariant (D1634)

`GcsInv`: `BrInv` and FEAT_GCS not implemented. Then the GCS push of BL and the GCS pop of RET are
unreachable (`gcsPushAt` is false), and BL (link to X30, direct call) and RET (return to a public
register) are `Quiet`. The direct branches are quiet under `GcsInv` too (`GcsInv` implies `BrInv`),
so all eight branch forms share one invariant.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

/-- The branch invariant with the guarded control stack not implemented. -/
@[expose] def GcsInv (r : Regs) : Prop := BrInv r ∧ featureAt r .FEAT_GCS = false

theorem gcsPushAt_off {r : Regs} (h : featureAt r .FEAT_GCS = false) :
    Forms.Branch.gcsPushAt r = false := by
  simp [Forms.Branch.gcsPushAt, Forms.Branch.gcsSelected, h]

theorem quiet_BL (x : BitVec 26) : Quiet GcsInv (Forms.Branch.BL.exec.prog x) :=
  .skip (.testF (fun _ h => gcsPushAt_off h.2)
    (.peek fun _ => .setRegs (.peek fun _ => quiet_branchProg (fun _ h => h.1) _ _ _)))

theorem quiet_RET (x : Forms.Branch.RET.Fields) : Quiet GcsInv (Forms.Branch.RET.exec.prog x) :=
  .bump (.peek fun _ => .skip (.testF (fun _ h => gcsPushAt_off h.2)
    (.setRegs (quiet_branchProg (fun _ h => h.1) _ _ _))))

variable [A : Facts]

/-- `GcsInv` depends only on `PSTATE.BTYPE` and `FeatureImpl`. -/
theorem gcsInv_frames {fp : Footprint} {g : Regs → Regs} (fr : fp.Frames g)
    (hb : ∀ w ∈ fp, w.overlaps (.pstate .BTYPE) = false)
    (hf : ∀ w ∈ fp, w.overlaps (.field .FeatureImpl) = false) {r : Regs} (h : GcsInv r) :
    GcsInv (g r) :=
  ⟨brInv_frames fr hb hf h.1,
    (FeatureGate.feature_agree .FEAT_GCS (A.agree_of_frames fr hf r)
      (List.mem_singleton_self _)) ▸ h.2⟩

end IsaWitness.Forms.TwoRun
