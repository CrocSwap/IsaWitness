/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrame
/-!
# The frame of a whole S3 `.instr` cycle (Doug D1746; Phase C M1a P5-2a)

Exports `InstrFrame.cycle_agree`: under S3's hypotheses at the cycle start, an `InstrCycle s t`
keeps every location disjoint from the reach footprints, `endFp`, and the writes and call frames
of the fetched word's forms (`FormAvoids`), and `InstrFrame.prog_agree_ds` (the program frame
with S3's `DrawsSafe`). New modules only; no existing or signed file changes.
-/
