/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.FetchProjection
public import IsaWitness.Cycle.Proof.L6.L3A.DescInjAtFetch
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncWrites
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncFault
public import IsaWitness.Cycle.Proof.L6.L3A.FlatStoreCut

/-!
# [X] L6 Lane L3A PR3 exports (D1044)

Exports `FetchProjection` (`reachFetch_frame`, `projRegs_of_reachFetch`, `events_of_reachFetch`),
`DescInjAtFetch` (`descDisjoint_of_reachFetch`, `el0PAInjOn_of_reachFetch`),
`AsyncWrites`, `AsyncFault`, and `FlatStoreCut`.
-/

namespace IsaWitness.Export.L6MemFetchProj
open IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

public section

export IsaWitness.Cycle.Proof.L6.L3A (
  reachFetch_frame
  projRegs_of_reachFetch
  events_of_reachFetch
  descDisjoint_of_reachFetch
  el0PAInjOn_of_reachFetch
  walkBytesKept_refl
  codeBytesKept_refl
  walkBytesKept_trans
  codeBytesKept_trans
  wordFetch357S_of_disjoint_writes
  wordFetch357S_of_disjoint_chain
  fault_of_walk_kept
  fault_of_disjoint_writes
  storeRanges_mem_iff
  storeRanges_disjoint_of_lt
)

end

end IsaWitness.Export.L6MemFetchProj
