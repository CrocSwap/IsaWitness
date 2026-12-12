/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.Tests
public import IsaWitness.Std.Cycle.RegistryV2.Model.Bridge.RankSearch
import all IsaWitness.Std.Base.Decode.SimdRouting

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
public section
universe u

open Sail IsaWitness.Std.Decode.SimdRouting
namespace Bridge

theorem rank_target (rs : List Route) {w mask value : BitVec 32} {floor : Option Int}
    {see target : Int} {excluded : List Guard} (pinned : w &&& mask = value)
    (lower : FromFloor floor see) (lt : see < target) (rejects : Rejects w excluded)
    (cert : selectTarget mask value floor target excluded rs = true) :
    rankSearch see (tests w rs) = some target := by
  induction rs with
  | nil => cases cert
  | cons r rs ih =>
    rw [selectTarget] at cert
    change (if r.matches w see then some r.see else rankSearch see (tests w rs)) = _
    by_cases eq : r.see = target
    · have test : r.guard.determine mask value = some true := by simpa [eq] using cert
      have active : r.matches w see = true := by
        have h : (see <b target) = true := decide_eq_true lt
        simp only [Route.matches, r.guard.determine_sound pinned test, eq, h, Bool.and_self]
      rw [ite_eq_left active, eq]
    · have both : r.skipped mask value floor excluded = true ∧
          selectTarget mask value floor target excluded rs = true := by simpa [eq] using cert
      have off := Route.skipped_sound pinned lower rejects both.1
      rw [ite_eq_right (by rw [off]; decide)]
      exact ih both.2

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
