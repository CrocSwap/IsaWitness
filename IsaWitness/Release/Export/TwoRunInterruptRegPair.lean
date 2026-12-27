/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Release.Export.TwoRunInterruptReplay

/-! Record a register frame relative to each run's own decoder input.
Only designated register locations must agree between runs. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable {obs R W : List Loc} {r₀ a₀ : Regs} {r a : State}

/-- Two updates that frame the same footprint keep agreement at a location
outside it. -/
theorem agreeFramesPair {fp : Footprint} {g g' : Regs → Regs} (fr : fp.Frames g)
    (fr' : fp.Frames g') {l : Loc} (hl : ∀ w ∈ fp, w.overlaps l = false) {r r' : Regs}
    (h : Agree [l] r r') : Agree [l] (g r) (g' r') :=
  Facts.agree_trans (Facts.agree_symm (Facts.agree_of_frames fr hl r))
    (Facts.agree_trans h (Facts.agree_of_frames fr' hl r'))

end IsaWitness.Release.Export.Interrupt
end
