/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStepAll

public section
namespace IsaWitness.Release.Export.InstructionFacts.FormsStepAll
open IsaWitness.Std IsaWitness.Forms.Impl
set_option autoImplicit false

export _root_.IsaWitness.Release.FormsStepAll (formsStep_all)

/-- The scalar integer ABS entry exercises the table dispatch premise. -/
theorem absEntry : ∃ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d :=
  ⟨.abs_aarch64_instrs_integer_arithmetic_unary_abs, _, rfl⟩

end IsaWitness.Release.Export.InstructionFacts.FormsStepAll
