/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Agreement

@[expose] public section
open IsaWitness.Std
namespace IsaWitness.Std.UserView
set_option autoImplicit false

@[expose] abbrev SameNonRegs : State → State → Prop := IsaWitness.ModelIface.SameNonRegs

end IsaWitness.Std.UserView
