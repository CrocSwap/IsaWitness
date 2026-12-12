/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

namespace IsaWitness.Chip.GB10
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

private theorem initial_hit (p : Pattern model) (hp : p ∈ patterns) (w : BitVec 32)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) : p.active w (-1) := by
  have all : patterns.all (fun a => decide ((-1 : Int) < a.descriptor.seeIndex)) = true := by
    decide +kernel
  exact ⟨of_decide_eq_true (List.all_eq_true.mp all p hp),hit⟩

/-- A raw mask hit gives a query at the initial SEE floor. Every admitted
query for that same word selects the same key, even at a different floor. -/
public theorem sve_fetch_query (w : BitVec 32) (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    ∃ q : Query, q.word = w ∧ q.floor = -1 ∧ (decoder Empty).select q = some p.key ∧
      ∀ q' : Query, q'.word = w → (decoder Empty).select q' = some p.key := by
  have active := initial_hit p hp w hit
  refine ⟨⟨w,-1,p,hp,active⟩,rfl,rfl,pattern_first masks_separated hp active,?_⟩
  intro q' eq
  obtain ⟨a,ha,ok⟩ := q'.admitted
  have key := active_unique masks_separated ha hp (initial_hit a ha w (eq ▸ ok.2)) active
  rw [← key]
  exact pattern_first masks_separated ha ok

end IsaWitness.Chip.GB10
