/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Descriptor
public import IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
variable {model : String} {k : Key model}

/-- All V1 user-entry checks, indexed by a descriptor instead of a constructor. -/
structure Ready (f : Descriptor k) (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  aarch64 : s.regs.PSTATE.nRW = 0#1
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  seeLt : Register.SEE.get s.regs < f.seeIndex
  seeGe : ∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs
  /-- (v2.3) No Exception level above EL0 implements AArch32. With EL0 in AArch64, an AArch32 EL1, EL2 or EL3 is an
  architecturally illegal configuration, on which the model fails an assertion (for example in EffectiveTBI). With
  these features off, the model computes every Exception level as AArch64 without reading SCR_EL3 or HCR_EL2. -/
  noAArch32Above : featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
    featureAt s.regs .FEAT_AA32EL3 = false
  implementationParameters : ImplementationParametersWellFormed s.regs
  /-- (v2.3.1) The security-state encoding is one the model accepts (FEAT_RME only). -/
  securityEncoding : SecurityEncodingValid s.regs
  /-- (v2.4) The model-error census readiness atoms (`IsaWitness.Std.Base.Readiness`): implementation parameters and
  register encodings on which a model function would otherwise stop with an assertion. -/
  census : CensusReady s.regs

end
end IsaWitness.Std.RegistryV2
