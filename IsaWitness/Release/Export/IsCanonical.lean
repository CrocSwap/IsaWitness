/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Run
public import IsaWitness.Release.Function.IsCanonical.Main.AllocCall
public import IsaWitness.Release.Function.IsCanonical.SegB.Initial
public import IsaWitness.Release.Function.IsCanonical.SegB.Args
public import IsaWitness.Release.Function.IsCanonical.SegB.LessCall
/-!
# isCanonical trace certificates for the v2 image

The early exit returns after 15 instructions. The main path has a prefix through the
allocator BL and a prefix from its return to the lessThanBit BL.
Both calls require a safe contract and proofs of the entry obligations.
-/
