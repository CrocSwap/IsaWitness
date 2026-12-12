/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.NoAbove
public import IsaWitness.Std.Cycle.RegistryV2.Bind.RetryKeys
public import IsaWitness.Std.Cycle.RegistryV2.Sve.LegacyApart
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Base.Inventory.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Defs.Defs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.RegistryV2.Sve
set_option maxRecDepth 8192

theorem noSveAbove {w : BitVec 32} {f : Form} (first : classifyForm w = some f)
    (floor : Int) : sveSearch (.above w floor) = none := by
  simp only [sveSearch]
  cases hit : firstActive w floor (patterns.map Pattern.clause) with
  | none => rfl
  | some k =>
    obtain ⟨p, hp, ha, _⟩ := pattern_selected hit
    have hm := List.find?_some first
    exact (legacy_apart (List.mem_of_find?_eq_some first) hp hm ha).elim

theorem noTargetAboveSve {w : BitVec 32} {p : Pattern model} (hp : p ∈ patterns)
    (ha : p.active w (-1)) :
    classifyFormAbove p.descriptor.seeIndex w = none ∧
    sveSearch (.above w p.descriptor.seeIndex) = none := by
  constructor
  · cases h : classifyFormAbove p.descriptor.seeIndex w with
    | none => rfl
    | some f =>
      have hm := List.find?_some h
      simp only [Bool.and_eq_true] at hm
      exact (legacy_apart (List.mem_of_find?_eq_some h) hp hm.2 ha).elim
  · exact no_above hp ha

end
end IsaWitness.Std.RegistryV2.Bind
