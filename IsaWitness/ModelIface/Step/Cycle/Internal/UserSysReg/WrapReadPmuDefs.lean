/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false

def ReadPmuNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  (op0 = 3 ∧ op1 = 3 ∧ crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15 ∧ 0 ≤ op2 ∧ op2 ≤ 7) ∨
  (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 1)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
