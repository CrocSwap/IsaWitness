/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data

@[expose] public noncomputable section

namespace IsaWitness.Release.Export.D2049.SvebKit9

set_option autoImplicit false
set_option linter.unusedVariables false

open ArmFull ArmFull.Functions

/-- The ADD's write as a GPR function: `X0 := AddWithCarry X0 0 0`. -/
noncomputable abbrev addF (g : Vector (BitVec 64) 31) : BitVec 64 :=
  (AddWithCarry g[0] (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 false
    (IsaWitness.Forms.Impl.Forms.AddSubImm.immOf 0#12 0#1))
    (IsaWitness.Forms.Impl.Forms.AddSubImm.cin false)).1

end IsaWitness.Release.Export.D2049.SvebKit9
