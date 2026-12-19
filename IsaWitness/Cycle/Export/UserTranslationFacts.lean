/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.AsyncAlias
public import IsaWitness.Cycle.Proof.User.Translation.AsyncProjectionExact
public import IsaWitness.Cycle.Proof.User.Translation.DescInjAtFetch
public import IsaWitness.Cycle.Proof.User.Translation.FlatAccessDisjoint
public import IsaWitness.Cycle.Proof.User.Translation.FlatDescTaken
public import IsaWitness.Cycle.Proof.User.Translation.FlatMixedCut
public import IsaWitness.Cycle.Proof.User.Translation.FlatRangeImage
public import IsaWitness.Cycle.Proof.User.Translation.FlatStoreCut
public import IsaWitness.Cycle.Proof.User.Translation.LastPhysical
public import IsaWitness.Cycle.Proof.User.Translation.LastPhysicalByte
public import IsaWitness.Cycle.Proof.User.Translation.NextFetchResidual

public section
namespace IsaWitness.Cycle.Export.UserTranslationFacts
export IsaWitness.Cycle.Proof.User.Translation (
  async_alias
  async_alias_value
  async_outside_range
  async_projection_exact
  descDisjoint_of_reachFetch
  descDisjoint_of_taken_flags
  el0PAInjOn_of_reachFetch
  flatAccessBytes_append
  flatAccessBytes_kind
  flatAccessBytes_load_noWrite
  flatAccessBytes_store_noRead
  flatMixed_load_store
  flatMixed_store_load
  fold_lastPhysical
  lastPhysical
  next_fetch_residual
  noReadOfWrite_append
  noReadOfWrite_load
  noReadOfWrite_load_store
  noReadOfWrite_store
  noReadOfWrite_store_load
  storeRanges_after
  storeRanges_before
  storeRanges_disjoint_of_lt
  storeRanges_mem_iff
  writable_inj_of_execInvW
  writable_inj_of_taken
)
end IsaWitness.Cycle.Export.UserTranslationFacts

namespace IsaWitness.Cycle.Export.UserTranslationFacts.IncreasingStores
export IsaWitness.Cycle.Proof.User.Translation.IncreasingStores (
  append_loads
  loads_append
)
end IsaWitness.Cycle.Export.UserTranslationFacts.IncreasingStores

end
