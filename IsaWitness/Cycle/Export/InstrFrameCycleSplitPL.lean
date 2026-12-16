/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrameSplitPL
/-!
# The frame of an S3 `.instr` cycle with per-update program writes (Doug D1746; M1a P5-6b, E1)

Exports `InstrFrame.prog_agree_PS`, `InstrFrame.formProg_agree_PS` and
`InstrFrame.cycle_agree_splitPL`: the cycle frame of `cycle_agree_split` under `FormAvoidsOkPL`,
whose writes half is per register update. New modules only.
-/
