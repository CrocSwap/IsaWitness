/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Proof.InstrFrame.EndUser
/-!
# Instruction-cycle phases and end frame (Doug D1746; Phase C M1a P5-1)

Exports, under S3's hypotheses at the cycle start (`S3HypFullG`, `CfgScope`, `WitnessedRetry`,
`S3RunScope`) and `[S3V2Top.Facts canon]`:
- `InstrFrame.decodeExecute_eq_prog`: `__DecodeExecute` at the pre-decode state is the executing
  case program (direct or SEE retry);
- `InstrFrame.instrOk_phases` / `instrTaken_phases`: the run equations of the cycle end;
- `InstrFrame.endAgree` / `endAgree_taken`: every location outside `endFp` (`CycleAmbient ++
  userEndFp`; `userEndFp` on the exception-taken arm) keeps its value from `sMid` to `t`;
- `InstrFrame.endAgree_projRegs` / `endAgree_taken_projRegs`: the user registers likewise, except
  the PC (sve-byte B1).
New modules only; no existing or signed file changes.
-/
