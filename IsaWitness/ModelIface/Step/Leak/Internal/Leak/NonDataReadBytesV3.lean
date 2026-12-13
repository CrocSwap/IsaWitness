/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV3
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

def nonDataReadBytesV3 (es : List Event) : List Nat :=
  es.flatMap fun
    | e@(.memRead _ _ _ k _) => if isExplicitV3 k then [] else readBytes e
    | _ => []

end IsaWitness.Std.Leak
end
