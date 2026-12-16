/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleFetchPair

/-!
# [X] `Release.Export.TwoRunFetch`: discharged `SFetchPairAt` for cycle fetch (D1678 b1)

Public export of `agree_fetchInstrRegs`, `FetchReady`, `sFetchPairAt_discharged`,
`sFetchPairAt_discharged_grade`, and `sFetchPairAt_cyclePubE`, discharging `tworun`'s narrowed
`SFetchPairAt` premise for AArch64 EL0 normal-return instruction fetch on backed public code
memory.
-/
