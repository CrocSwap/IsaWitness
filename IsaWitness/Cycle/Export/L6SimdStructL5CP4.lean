/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5C.EntryCycle387
public import IsaWitness.Cycle.Proof.L6.L5C.BTypeWriteProjection
public import IsaWitness.Cycle.Proof.L6.L5C.SvcFlatRead
public import IsaWitness.Cycle.Proof.L6.L5C.EntryLivenessKinds
public import IsaWitness.Cycle.Proof.L6.L5C.UndefinedProjectionCore

/-!
# [X] L6 Lane L5C PR4 (`M3` A40) exports (D1126)

Exports `EntryCycle387` (`ExactFormExit`, `FormExitFP`, `ExactFormExit.fp`,
`exactFormExit_of_runOK2P`, `entryOffsetFP_of_entryOffset`), `BTypeWriteProjection`,
`SvcFlatRead`, `EntryLivenessKinds`, and `UndefinedProjectionCore`.
-/

namespace IsaWitness.Export.L6SimdStructL5CP4
open IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5C (
  ExactFormExit FormExitFP ExactFormExit.fp exactFormExit_of_runOK2P entryOffsetFP_of_entryOffset
  btypeCompat_disjoint_projection errorQuiet_markCompatible
  memOf_eq_of_mem readableLeaf_of_mem_cfg flatWordAt_congr
  not_partTakenTerm_mem not_partTakenTerm_exc not_partTakenTerm_barrier
  not_partTakenTerm_barrierExt partTakenTerm_sys_writePState
  undefined_entryOffset_of_proj
)
end

end IsaWitness.Export.L6SimdStructL5CP4
