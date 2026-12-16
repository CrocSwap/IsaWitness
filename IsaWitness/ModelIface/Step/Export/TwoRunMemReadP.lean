/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPair

/-!
# [X] `ModelIface.Step.Export.TwoRunMemReadP`: aligned EL0 `Mem_read__1` (LDP) two-run pairing

Re-exports `memReadP_qty_pair_both` (16B/8B within a 16-byte quantity) and
`memReadP_cross_pair_both` (8B/4B-aligned pair crossing a 16-byte boundary, splitting into two
half-width reads) for `Release.TwoRun` to discharge `LdpOffset` (`LDP` 64-bit signed offset).
-/
