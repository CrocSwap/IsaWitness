/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.Locs
public import IsaWitness.Cycle.Proof.InstrFrame.Reach
public import IsaWitness.Cycle.Proof.InstrFrame.Prog
/-!
# Instruction-cycle frame (Doug D1716; Phase C M1a)

Exports the generic preservation lemmas for an S3 `.instr` cycle: the configuration atoms,
chip parameters and synchronization configuration transfer over agreeing registers
(`InstrFrame.Locs`), the reach phase keeps every location outside its footprints
(`InstrFrame.Reach`), and a case program keeps every location outside its writes and call frames
(`InstrFrame.Prog`). New modules only; no existing or signed file changes.
-/
