/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncReadOutside
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncCode
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncDescWrites
public import IsaWitness.Cycle.Proof.L6.L3A.FlatCodeFrame
public import IsaWitness.Cycle.Proof.L6.L3A.FlatAccessDefs
public import IsaWitness.Cycle.Proof.L6.L3A.FlatAccessDisjoint
public import IsaWitness.Cycle.Proof.L6.L3A.FlatStoreRanges
public import IsaWitness.Cycle.Proof.L6.L3A.FlatMixedCut

/-!
# [X] L6 Lane L3A PR2 exports (D1044)

Exports M8 AsyncFetch locality (`AsyncReadOutside`, `AsyncCode`, `AsyncDescWrites`,
`FlatCodeFrame`) and M5 FlatMemMap access-list algebra (`FlatAccessDefs`, `FlatAccessDisjoint`,
`FlatStoreRanges`, `FlatMixedCut`).
-/

namespace IsaWitness.Export.L6MemFetchAsync
open IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false

public section

export IsaWitness.Cycle.Proof.L6.L3A (
  el0ReadPA?
  async_read_local
  WalkBytesKept
  CodeBytesKept
  WalkBytesKept.walk
  WalkBytesKept.of_fold
  CodeBytesKept.of_fold
  CodeBytesKept.updated
  CodeBytesKept.word
  wordFetch357S_of_local
  async_walk_outside
  async_translate_writes
  async_inj_writes
  flatWordAt_congr
  chipPremises_of_regs_eq
  flatAccessBytes
  IncreasingStores
  IncreasingStores.nodup_writes
  IncreasingStores.separated
  flatAccessBytes_append
  flatAccessBytes_kind
  flatAccessBytes_store_noRead
  flatAccessBytes_load_noWrite
  noReadOfWrite_store
  noReadOfWrite_load
  noReadOfWrite_append
  noReadOfWrite_store_load
  noReadOfWrite_load_store
  storeRanges
  storeRanges_increasing
  storeRanges_separated
  storeRanges_length
  storeRanges_index
  storeRanges_nodup
  IncreasingStores.append_loads
  IncreasingStores.loads_append
  flatMixed_store_load
  flatMixed_load_store
)

end

end IsaWitness.Export.L6MemFetchAsync
