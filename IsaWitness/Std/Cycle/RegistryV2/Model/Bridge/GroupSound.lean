/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.GroupCert
public import IsaWitness.Std.Cycle.RegistryV2.Model.Select

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

private def scan (w : BitVec 32) : List (Guard × Group) → Group
  | [] => .dataProcFPSIMD
  | (g, k) :: tail => if g.test w then k else scan w tail

private theorem sound {w mask value : BitVec 32} (pin : w &&& mask = value)
    {k : Group} (gs : List (Guard × Group)) (h : groupCert mask value gs = some k) :
    scan w gs = k := by
  induction gs with
  | nil => exact Option.some.inj h
  | cons x xs ih =>
    obtain ⟨g, j⟩ := x
    rw [groupCert] at h
    rw [scan]
    cases eq : g.determine mask value with
    | none => rw [eq] at h; cases h
    | some b =>
      rw [eq] at h
      rw [g.determine_sound pin eq]
      cases b with
      | false => exact ih h
      | true => exact Option.some.inj h

theorem group_sound {w mask value : BitVec 32} {k : Group}
    (pin : w &&& mask = value) (h : groupCert mask value groupCases = some k) :
    select w = k := by
  change scan w groupCases = k
  exact sound pin groupCases h

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
