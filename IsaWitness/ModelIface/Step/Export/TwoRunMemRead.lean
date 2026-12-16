/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPair

/-!
# [X] `ModelIface.Step.Export.TwoRunMemRead`: aligned EL0 `Mem_read` two-run pairing (D1678)

Re-exports `memSingleRead_aligned_pair`, `memRead_aligned_pair`, `memSingleRead_aligned_fault_pair`,
`memRead_aligned_fault_pair`, `memRead_aligned_pair_both`, `DataAbortReady`, and the
`UserContentRegsEq` helper lemmas for `Release.TwoRun` to discharge aligned EL0 GPR loads
(both normal-return and translation-fault branches) under `TablesPublic pubMem`.
-/
