/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.ReadableLeaf
public import IsaWitness.Cycle.Proof.L6.WordFromFlat
public import IsaWitness.Cycle.Proof.L6.TakenRegsFP
public import IsaWitness.Cycle.Proof.L6.PremisesApi
public import IsaWitness.Cycle.Proof.L6.SvcClassify

/-!
# [X] L6 Lane L1 core exports (D1040 L1-PR1)

Exports `ReadableLeaf.fetch_read`, `WordPremises.of_flat`, `TakenRegsFP` algebraic lemmas,
`L1CycleStartPremises` ↔ `S3HypFullG`, and `SvcClassify` (`classifyForm_svc`, `classify_form`).
-/

namespace IsaWitness.Export.L6Core
open IsaWitness.Cycle.Proof.L6
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6 (
  readableLeaf_fetch_read
  altWord_of_fetch
  flatWordAt_eq_fetch
  wordPremises_of_flat
  fpsrSets_refl
  fpsrSets_trans
  projRegsFP_refl
  projRegsFP_trans
  projEndFP_congr
  svcHost_of_hcr
  l1CycleStart_toS3HypFullG
  l1CycleStart357S_toL1
  l1CycleStart357S_toS3HypFullG
  svc_disjoint_all
  matchesForm_svc_of_word
  classifyForm_svc
  classify_form
  classifyAbove_form
  classifyFormAbove_svc
)
end

end IsaWitness.Export.L6Core
