/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Run
public import IsaWitness.Release.Function.IsCanonical.Main.AllocCall
public import IsaWitness.Release.Function.IsCanonical.SegB.Initial
public import IsaWitness.Release.Function.IsCanonical.SegB.Args
public import IsaWitness.Release.Function.IsCanonical.SegB.LessCall
public import IsaWitness.Release.Function.IsCanonical.RC.Initial
public import IsaWitness.Release.Function.IsCanonical.RC.Args
public import IsaWitness.Release.Function.IsCanonical.Tail.Output
public import IsaWitness.Release.Function.IsCanonical.Card.Dispatch
public import IsaWitness.Release.Function.IsCanonical.Card.Calls
public import IsaWitness.Release.Function.IsCanonical.Card.Reads
public import IsaWitness.Release.Function.IsCanonical.Card.Initial
public import IsaWitness.Release.Function.IsCanonical.Main.Stack
/-!
# isCanonical trace certificates for the v2 image

The early exit returns after 15 instructions. The main path has a prefix through the
allocator BL and a prefix from its return to the lessThanBit BL.
When the comparison preserves the header, rc = 1 forces the fall-through to the free call.
All three calls require a safe contract and proofs of the entry obligations.
After free returns, the eight remaining cycles restore the saved registers and return to saved LR.
-/
