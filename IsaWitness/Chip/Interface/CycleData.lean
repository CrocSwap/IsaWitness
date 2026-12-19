/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Features

/-! Feature tests over the model's chip feature registers. -/
@[expose] public noncomputable section
namespace IsaWitness.Chip.CycleData
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

abbrev aa64el0 (s : State) : Prop := featureAt s.regs .FEAT_AA64EL0 = true

abbrev noAArch32Above (s : State) : Prop :=
    featureAt s.regs .FEAT_AA32EL1 = false ∧
    featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false

abbrev ls64Dep (s : State) : Prop :=
  featureAt s.regs .FEAT_LS64_V = true ∨ featureAt s.regs .FEAT_LS64_ACCDATA = true →
    featureAt s.regs .FEAT_LS64 = true

abbrev noMteStoreOnly (s : State) : Prop := featureAt s.regs .FEAT_MTE_STORE_ONLY = false

abbrev mte4PAuth2 (s : State) : Prop :=
  featureAt s.regs .FEAT_MTE4 = true → featureAt s.regs .FEAT_PAuth2 = true

end IsaWitness.Chip.CycleData
