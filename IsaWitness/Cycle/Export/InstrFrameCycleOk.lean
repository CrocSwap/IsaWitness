/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrameOk
/-!
# The frame of an S3 `.instr` cycle under `FormAvoidsOk` (Doug D1746; Phase C M1a P5-4)

Exports `InstrFrame.cycle_agree_P`: under S3's hypotheses at the cycle start, the call scopes
`S3RunScope`/`S3RetryScope`, and a call-site precondition `P` determined by `ls` and holding at the
start, an `InstrCycle s t` keeps `ls`, given `FormAvoidsOk S P` for the fetched word. Also
`prog_agree_P`, the program frame along the cycle's own results (`CycleRes`). New modules only.
-/
