/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- SVE data accesses are explicit for both streaming flags. -/
def isExplicitV3 : Access_kind arm_acc_type → Bool
  | .AK_explicit _ | .AK_arch (.SAcc_ASIMD _) | .AK_arch (.SAcc_SVE _) => true
  | _ => false

end IsaWitness.Std.Leak
end
