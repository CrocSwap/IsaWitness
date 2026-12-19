/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open IsaWitness.Std
namespace IsaWitness.Std.Leak.FetchND.V3
set_option autoImplicit false

/-- Non-updating fetch events are bounded descriptor or instruction reads and markers. -/
def FetchRead : Event → Prop
  | .memRead a n _ k _ => a + n ≤ 2^64 ∧ (k = .AK_ifetch () ∨ k = .AK_ttw ())
  | .memWrite .. => False
  | _ => True

def ReadLog (s t : State) : Prop :=
  ∃ es, t.events.toList = s.events.toList ++ es ∧ ∀ e ∈ es, FetchRead e

/-- The log contains an actual instruction payload as well as satisfying the read bounds. -/
def WordLog (s t : State) : Prop :=
  ∃ es, t.events.toList = s.events.toList ++ es ∧ (∀ e ∈ es, FetchRead e) ∧
    ∃ pa va, Event.memRead pa 4 (some va) (.AK_ifetch ()) false ∈ es

end IsaWitness.Std.Leak.FetchND.V3
