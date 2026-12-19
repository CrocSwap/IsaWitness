/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
set_option autoImplicit false

def ReadBrbNoOk (op0 op1 crn crm op2 : Int) : Prop :=
  op0 = 2 ∧ op1 = 1 ∧ crn = 8 ∧ 0 ≤ crm ∧ crm ≤ 15 ∧
  (op2 = 0 ∨ op2 = 1 ∨ op2 = 2 ∨ op2 = 4 ∨ op2 = 5 ∨ op2 = 6)

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
