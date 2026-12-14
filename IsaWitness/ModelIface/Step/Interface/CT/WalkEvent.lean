/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.CT.Event

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.CT
set_option autoImplicit false

/-- Translation markers and descriptor accesses only. A separate width check removes
the device-read case in the translation derivation. -/
def descriptorEvent : Event → Bool
  | .translationStart _ | .translationEnd _ => true
  | .memRead _ _ _ (.AK_ttw _) _ | .memWrite _ _ _ (.AK_ttw _) _ _ => true
  | _ => false

def PositiveEvent (e : Event) : Prop :=
  (match e with | .memRead _ n _ _ _ => n = 4 | _ => False) ∨ descriptorEvent e = true

end IsaWitness.Std.CT
