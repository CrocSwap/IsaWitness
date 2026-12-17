/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchP
public import IsaWitness.Release.TwoRun.CT0VE

/-!
# [X] `Release.Export.CT0Chain`: the CT0 chain at a card's own labels (D2122 T6)

A card's per-word labels drop secret registers from the public set and change at the decode; its
start label carries `FetchReady`, which an error state need not keep.
* `instructionExecute_spair_fetchedW_nuP` (`CycleFetchP`): the fetched instruction step from
  `⟨S.lab, q₀⟩` to `E` (error label `S`), public sets `CyclePubOK`, the decode `S → E`.
  `instructionExecute_spair_fetchedW_nu₀_of_P`: ct-m3's `nu₀` is its `E = S`, `cyclePubE` case.
* `topLevel_spair_nsRE`, `ct0V_chain_RE` (`CT0VE`): the top-level step and the indexed CT0 chain
  with a separate error label per index, the end scope by one run (`StepPair.upgrade`).
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun (instructionExecute_spair_fetchedW_nuP
  instructionExecute_spair_fetchedW_nu₀_of_P topLevel_spair_nsRE ct0V_chain_RE)
