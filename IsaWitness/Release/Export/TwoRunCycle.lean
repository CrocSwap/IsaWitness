/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue
public import IsaWitness.Release.TwoRun.CycleFrame

/-!
# [X] `Release.Export.TwoRunCycle`: the C6 cycle lift's prologue pairing (D1678)

Piece 1 of the C6 cycle lift. Landed so far: `cycleDraws_spair` (the cycle's request draws pair
from every `SLow S` pair, with equal requests and no events; claim condition `CC-TR-UNKNOWN`,
`Std.TwoRun.OraclePublic`) and `resetCheck_spair` (off reset, from `BttNotReset` in the state
invariant) and `takePending_spair_instr` (the interrupt poll on `.instr` cycles, both polls
`false`; Doug D1698; OPEN premise `TpiChoicePair`). Single-run forms:
`ModelIface.Step.Export.TwoRunCycle.cycleDraws_run`, `resetCheck_run`, `takePending_false_same`.
Piece 2a (the instruction frame, `Release.TwoRun.CycleFrame`), so far: `userPrefix_spair`,
`userFetchAddr_spair`, `reachFetch_spair` (S3's `ReachFetch` in both runs). Not yet: `userMid`,
the cycle end, the fetch and the form step. Nothing here is a CT0 claim for the cycle.

Claim conditions: `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`: UNKNOWN values are chosen
independently of the secret) and `CC-TR-IRQPUBLIC` (Doug D1698: the interrupt schedule, i.e. at
which program step an interrupt is taken, is the same in both runs, chosen by the environment
independently of the secret; interrupt-taking cycles are kernel events, and the kernel handler is
outside the claim, the OS contract preserving the program view).
-/

public section
namespace IsaWitness.Release.Export.TwoRunCycle
export IsaWitness.Release.TwoRun (cycleDraws_spair resetCheck_spair TpiChoicePair
  takePending_spair_instr userPrefix_spair userFetchAddr_spair reachFetch_spair)
export IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run resetCheck_run
  takePending_false_same prefixDrawn userPrefix_run pipe_frames
  fetchAddrSet fetchAddrFp userFetchAddr_run' fetchAddr_frames fetchAddr_agree)
end IsaWitness.Release.Export.TwoRunCycle
