/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunInterruptRegPair
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunMemPolicy

/-! Run a descriptor body under two access descriptors. The reference and
the actual run draw their descriptors independently. They meet again in the
continuation of the memory call. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

theorem occRegs {site : Nat} {r r' : State} {l : ChoiceLabel}
    (h : (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r') : r'.regs = r.regs := by
  unfold PreSail.occLabel at h
  cases h
  rfl

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

end IsaWitness.Release.Export.Interrupt.Replay
end
