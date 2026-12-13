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

def dataVATraceV3 (es : List Event) : List (Option Nat × Nat × Bool) :=
  es.filterMap fun
    | .memRead _ n va k _ => if isExplicitV3 k then some (va, n, false) else none
    | .memWrite _ n va k _ _ => if isExplicitV3 k then some (va, n, true) else none
    | _ => none

end IsaWitness.Std.Leak
end
