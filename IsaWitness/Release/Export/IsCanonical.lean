/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Run
public import IsaWitness.Release.Function.IsCanonical.Main.AllocCall
public import IsaWitness.Release.Function.IsCanonical.SegB.Next
public import IsaWitness.Release.Function.IsCanonical.SegB.LessCall
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SiteStpHalf
/-!
# isCanonical trace certificates for the v2 image

The early exit returns after 15 instructions. The main path has a prefix through the
allocator BL and conditional cycle and call rules for the segment ending at lessThanBit.
Both calls require a safe contract and proofs of the entry obligations.
-/
