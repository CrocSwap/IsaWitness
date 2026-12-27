/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0170
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpA
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpB
import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT.FpcrImpC

public section
namespace IsaWitness.ModelIface.Step.CoreFpSupport
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Step.Cycle.Internal.S3UserSysCallsT
set_option autoImplicit false
set_option maxRecDepth 20000

/-- The model has no traps for floating-point exceptions, as measured on both core types of GB10. -/
theorem noTraps :
    __IMPDEF_boolean "Support trapping of floating-point exceptions" = pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of floating-point exceptions" = pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" =
      pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" =
      pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Overflow floating-point exceptions" = pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Underflow floating-point exceptions" = pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions" = pure false ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" =
      pure false :=
  ⟨rfl, rfl, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId⟩

end IsaWitness.ModelIface.Step.CoreFpSupport
