/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Snapshot

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
@[expose] public section
universe u

universe v
variable {I J R : Type} {P : I → Type u} {Q : J → Type v}

/-- A projection indexed by the target key. Copy explicit exclusions without
turning an absent source into one. A successful inverse must round-trip. -/
def embed (domain : List I) (key : I → J) [DecidableEq J]
    (convert : (i : I) → P i → Q (key i)) (s : Snapshot P R) : Snapshot Q R :=
  fun j =>
    match domain.find? (fun i => decide (key i = j)) with
    | none => none
    | some i =>
      if h : key i = j then
        match s i with
        | none => none
        | some (.excluded r) => some (.excluded r)
        | some (.enabled p) => some (.enabled (h ▸ convert i p))
      else none

end
end IsaWitness.Std.RegistryV2
