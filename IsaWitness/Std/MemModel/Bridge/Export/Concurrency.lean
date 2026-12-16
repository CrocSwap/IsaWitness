/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunMT
public import IsaWitness.Std.MemModel.Bridge.LinearizeMT
public import IsaWitness.Std.MemModel.Bridge.ObsChainMT
public section
/-!
# AX-bridge export: concurrency (Lane CO)

Stage C1 (N user threads sharing one candidate execution, `Interface/RunMT`):
* `crossAgentForward_of_blocks`: `BlocksAtBoundariesMT` gives `CrossAgentForward`.
* `obs_chain_cycle_MT`: every cycle of every user thread observes the replay of its log from the
  chained sequential memory `memAt R i`, under `RealizesRunMT` + `Cat.Consistent` +
  `CrossAgentForward`.
* `run_userCycleSCRun_at_memAt_MT`: the Sail-cycle form of the above.
-/
