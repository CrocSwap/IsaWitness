/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Winner
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankSearch
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.View

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail
namespace Bridge

theorem view_rank {α : Type} (see : Int) (cs : List (Site α)) (tail : List (Bool × Int)) :
    rankSearch see (view cs ++ tail) =
      match firstSite see cs with
      | none => rankSearch see tail
      | some c => some c.rank := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [view, List.map_cons, List.cons_append, rankSearch, firstSite, List.find?_cons]
    cases (c.pattern && see <b c.rank)
    · exact ih
    · rfl

theorem winner_rank (see : Int) (last : List (Site Unit)) (segments : List (List (Site Bool))) :
    (winner see last segments).map Prod.fst =
      rankSearch see (segments.flatMap view ++ view last) := by
  induction segments with
  | nil =>
    rw [List.flatMap_nil, List.nil_append, winner]
    have eq := view_rank see last []
    rw [List.append_nil] at eq
    rw [eq]
    cases firstSite see last <;> rfl
  | cons cs rest ih =>
    rw [List.flatMap_cons, List.append_assoc, view_rank, winner]
    cases firstSite see cs
    · exact ih
    · rfl

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
