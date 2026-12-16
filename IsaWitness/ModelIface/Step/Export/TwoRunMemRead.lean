/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPair

/-!
# [X] `ModelIface.Step.Export.TwoRunMemRead`: aligned EL0 `Mem_read` two-run pairing (D1678)

Re-exports `memSingleRead_aligned_pair` and `memRead_aligned_pair` for `Release.TwoRun` to
discharge `SMemReadPair` under `memReadLocs ⊆ pub ∧ TablesPublic pubMem`.
-/
