/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.QuietPoll
open ArmFull ArmFull.Functions
set_option autoImplicit false

/-- No interrupt is pending at `r`: no physical GIC interrupt, and no virtual interrupt for
EL0's regime (`TGE = 1`, or none of `AMO`/`IMO`/`FMO` routes one). -/
def QuietPend (r : Regs) : Prop :=
  Register.__GIC_Pending.get r = none ∧
    (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get r) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get r) = 0#1))

end IsaWitness.ModelIface.Arch.Export.QuietPoll
