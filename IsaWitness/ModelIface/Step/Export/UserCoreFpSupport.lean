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

/-- All eight answers are fixed in the pinned Sail model, independently of the PE. -/
theorem implemented :
    __IMPDEF_boolean "Support trapping of floating-point exceptions" = pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of floating-point exceptions" = pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Invalid Operation floating-point exceptions" =
      pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Divide by Zero floating-point exceptions" =
      pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Overflow floating-point exceptions" = pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Underflow floating-point exceptions" = pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Inexact floating-point exceptions" = pure true ∧
    __IMPDEF_boolean "IMPLEMENTED_trapping of Input Denormal floating-point exceptions" =
      pure true :=
  ⟨rfl, rfl, fpInv, fpDz, fpOvf, fpUnd, fpIx, fpId⟩

theorem noUnsupported (s t : IsaWitness.Std.State) :
    __IMPDEF_boolean "Support trapping of floating-point exceptions" s ≠ .ok false t := by
  rw [implemented.1]
  intro impossible
  cases impossible

end IsaWitness.ModelIface.Step.CoreFpSupport
