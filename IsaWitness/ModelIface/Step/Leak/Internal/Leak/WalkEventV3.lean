/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
open IsaWitness.Std.Translate
set_option autoImplicit false

def WalkEventV3 (e : Event) : Prop :=
  (match e with | .memRead pa _ _ _ _ => pa >>> 16 = GIC_BASE.toNat | _ => False) ∨
  dataVATraceV3 [e] = []

end IsaWitness.Std.Leak
end
