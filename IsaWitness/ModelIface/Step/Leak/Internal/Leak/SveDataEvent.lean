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

/-- Exactly the read/write events newly classified as explicit by V3. -/
def sveDataEvent : Event → Bool
  | .memRead _ _ _ (.AK_arch (.SAcc_SVE _)) _
  | .memWrite _ _ _ (.AK_arch (.SAcc_SVE _)) _ _ => true
  | _ => false

end IsaWitness.Std.Leak
end
