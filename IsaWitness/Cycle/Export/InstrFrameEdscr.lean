/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.Edscr
/-!
# Instruction-cycle frame: EDSCR fields (reviewer-2 MED-1 on D1716; Phase C M1a P4)

Exports `InstrFrame.Edscr`: the cycle prefix keeps every `EDSCR` field below `PipeAdv` (bit 25),
so `STATUS`, `HDE`, `TDA` and the `sys32 ._EDSCR` atoms over them keep their values. New module
only; no existing or signed file changes.
-/
