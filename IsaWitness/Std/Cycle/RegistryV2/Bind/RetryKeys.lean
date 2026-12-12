/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryDecoder
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Std.Cycle.RegistryV2.PatternTest

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.RegistryV2.Sve

/-- The caller identifies the V1 group. Only the root name matters for separation. -/
def legacyKey (group : Form → String) (f : Form) : Key model := ⟨group f, f.name⟩

/-- Unbounded SVE search, including queries with no active pattern. -/
def sveSearch : RetryQuery → Option (Key model)
  | .initial w => firstActive w (-1) (patterns.map Pattern.clause)
  | .above w floor => firstActive w floor (patterns.map Pattern.clause)

/-- Initial and above-floor queries share the same classifier extension.
Only selection is used for retry coverage, with no terminal or scope evidence. -/
def keyedDecoder (R : Type) (group : Form → String) (enable : Bool) :
    Decoder RetryQuery (Key model) R where
  select q := ((retryDecoder.select q).map (legacyKey group)).orElse
    (fun _ => if enable then sveSearch q else none)
  source q out := (∃ f, retryDecoder.source q (some f) ∧ out = some (legacyKey group f)) ∨
    (retryDecoder.source q none ∧ out = (if enable then sveSearch q else none))
  terminal := fun _ => False
  approved := fun _ _ _ => False

end
end IsaWitness.Std.RegistryV2.Bind
