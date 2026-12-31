/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.Std.CT
set_option autoImplicit false

/-- One position per raw event. Only the payload of a table update is redacted.
The scalar read pilot rejects explicit stores, exceptions and unclassified accesses. -/
def slot : Event → Option Event
  | e@(.translationStart _) | e@(.translationEnd _) => some e
  | e@(.memRead _ _ _ (.AK_ifetch _) _) => some e
  | e@(.memRead _ _ _ (.AK_ttw _) _) => some e
  | e@(.memRead _ _ _ (.AK_arch (.SAcc_NT_GPR _)) _) => some e
  | e@(.memRead _ _ _ (.AK_explicit _) _) => some e
  | .memWrite p n v (.AK_ttw k) _ t => some (.memWrite p n v (.AK_ttw k) none t)
  | .memRead _ _ _ (.AK_arch _) _ => none
  | .memWrite _ _ _ (.AK_explicit _) _ _ => none
  | .memWrite _ _ _ (.AK_ifetch _) _ _ => none
  | .memWrite _ _ _ (.AK_arch _) _ _ => none
  | .barrier _ | .barrierExt _ | .cacheOp _ | .tlbi _ => none
  | .takeException _ | .returnException _ => none

def Covered (es : List Event) : Prop := none ∉ es.map slot

/-- A cut records the actual append, ruling out both truncation and prefix changes. -/
def Cut (s t : State) (es : List Event) : Prop :=
  t.events.toList = s.events.toList ++ es ∧ Covered es

/-- Include physical location as well as the ordered access projected to the IM. -/
def explicitRead : Event → Option (Nat × Option Nat × Nat)
  | .memRead p n v (.AK_arch (.SAcc_NT_GPR _)) _ => some (p, v, n)
  | .memRead p n v (.AK_explicit _) _ => some (p, v, n)
  | _ => none

end IsaWitness.Std.CT
