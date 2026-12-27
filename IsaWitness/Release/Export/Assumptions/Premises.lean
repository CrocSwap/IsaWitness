/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Chip.Interface.CycleData

@[expose] public noncomputable section

namespace IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- Premises fixed by the chip and EL3 firmware configuration. -/
structure ChipPremises (s : State) : Prop where
  aa64el0 : IsaWitness.Chip.CycleData.aa64el0 s
  noAArch32Above : IsaWitness.Chip.CycleData.noAArch32Above s
  implementationParameters : ImplementationParametersWellFormed s.regs
  securityEncoding : SecurityEncodingValid s.regs
  census : CensusReady s.regs
  intCfg : UserView.CycleInterruptEntryConfig s.regs
  nonSecure : UserView.NonSecureCycle s.regs
  gcsEnRes0 : featureAt s.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1
  ls64Dep : IsaWitness.Chip.CycleData.ls64Dep s
  noMteStoreOnly : IsaWitness.Chip.CycleData.noMteStoreOnly s
  mte4PAuth2 : IsaWitness.Chip.CycleData.mte4PAuth2 s
  el3SysTrapRes0 :
    (featureAt s.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1) ∧
    (featureAt s.regs .FEAT_S1PIE = false → featureAt s.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1)

/-- Run-state premises at an EL0 cycle start. -/
structure RunPremises (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  seeClean : Register.SEE.get s.regs < 0
  noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0
  hacc : ifetchAcc s = some acc
  tr : FetchTranslationOutcome s s.regs._PC c acc
  noResidual : (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).residuals = []
  hnoReset : BttNotReset s.regs
  hnoIllegal : s.regs.PSTATE.IL = 0#1

end IsaWitness.Release.Export.Assumptions
