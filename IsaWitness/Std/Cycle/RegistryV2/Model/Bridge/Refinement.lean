/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Refined
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.TableLaw
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.GroupSound
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Target

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Cycle
namespace Bridge

theorem refine_root (f : Form) (leaf : Refined f f.mask f.value) : Aligned f := by
  intro real inst w see hm lower lt
  exact leaf real w see hm lower lt (eq_of_beq (Bool.and_eq_true_iff.mp hm).1)

theorem refine_split {f : Form} {mask value : BitVec 32} (bit : Nat)
    (left : Refined f (mask ||| BitVec.twoPow 32 bit) value)
    (right : Refined f (mask ||| BitVec.twoPow 32 bit) (value ||| BitVec.twoPow 32 bit)) :
    Refined f mask value := by
  intro real inst w see hm lower lt pin
  by_cases bitOn : w.getLsbD bit = true
  · apply right real w see hm lower lt
    rw [BitVec.and_or_distrib_left, pin, BitVec.and_twoPow, ite_eq_left bitOn]
  · apply left real w see hm lower lt
    rw [BitVec.and_or_distrib_left, pin, BitVec.and_twoPow, ite_eq_right bitOn, BitVec.or_zero]

theorem refine_skip {f : Form} {mask value : BitVec 32} (m v : BitVec 32)
    (hole : (m, v) ∈ f.reserved) (subset : mask &&& m = m) (same : value &&& m = v) :
    Refined f mask value := by
  intro real inst w see hm lower lt pin
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hm).2 (m,v) hole
  have eq : w &&& m = v := by
    rw [← same, ← pin, BitVec.and_assoc, subset]
  change ((w &&& m) != v) = true at h
  simp [eq] at h

theorem refine_take {g : Group} {rs : List Route} {f : Form} {mask value : BitVec 32}
    (law : TableLaw g rs) (group : groupCert mask value groupCases = some g)
    (cert : selectTarget mask value f.seeFloor f.seeIndex [] rs = true) :
    Refined f mask value := by
  intro real inst w see hm lower lt pin
  rw [group_sound pin group, law real w see]
  exact rank_target rs pin lower lt (by intro x hx; cases hx) cert

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
