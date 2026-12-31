/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public section
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model

/-- Exclude SVE loads and stores for both streaming flags. Other events are unrestricted. -/
def NoSveDataEventsV2 (evs : List Event) : Prop :=
  ∀ e ∈ evs, match e with
    | .memRead _ _ _ (.AK_arch (.SAcc_NT_SVE _)) _
    | .memWrite _ _ _ (.AK_arch (.SAcc_NT_SVE _)) _ _
    | .memRead _ _ _ (.AK_arch (.SAcc_SVE _)) _
    | .memWrite _ _ _ (.AK_arch (.SAcc_SVE _)) _ _ => False
    | _ => True

end IsaWitness.Std.Cycle.Proof
