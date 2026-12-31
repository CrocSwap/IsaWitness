/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- SVE data accesses are explicit for both streaming flags. -/
def isExplicitV3 : Access_kind arm_acc_type → Bool
  | .AK_arch (.SAcc_NT_GPR _) | .AK_arch (.SAcc_NT_ASIMD _) => true
  | .AK_arch (.SAcc_NT_SVE _) => true
  | .AK_explicit _ | .AK_arch (.SAcc_ASIMD _) | .AK_arch (.SAcc_SVE _) => true
  | _ => false

end IsaWitness.Std.Leak
end
