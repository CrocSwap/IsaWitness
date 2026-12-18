/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedRun
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.FirstReturn

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.CalleeSummary IsaWitness.Release.Export.UserCallView
set_option autoImplicit false

/-- Public ABI projection. Consumers need no private proofs from Returns or Saved. -/
theorem callPreserved [IsaWitness.ModelIface.Step.StepFacts] {s t : State} {C : Summary}
    (r : Returns C s t) (hs : FreeObj.Saved s t) :
    Preserved (userCallView s).toView (userCallView t).toView ∧
      (userCallView t).tpidr = (userCallView s).tpidr :=
  ⟨FreeObj.preserved r.2.2.1 hs, hs.2.2.2.2.1⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
