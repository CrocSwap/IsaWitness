/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Features

@[expose] public noncomputable section
open ArmFull
open IsaWitness.Std
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Bundled control-register premises for `AArch64_DataMemZero` V3 quietness. -/
structure ZeroControlRegs (r : Regs) : Prop where
  mte : featureAt r .FEAT_MTE2 = false
  tme : featureAt r .FEAT_TME = false

end IsaWitness.Std.Leak
