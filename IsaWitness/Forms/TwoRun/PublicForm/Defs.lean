/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
set_option autoImplicit false

/-- Is the location the low 128 bits of a vector register? -/
@[expose] def isVlow : Loc → Bool
  | .vlow _ => true
  | _ => false

end IsaWitness.Forms.TwoRun
