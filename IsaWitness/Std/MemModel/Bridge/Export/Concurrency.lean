/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunMT
public import IsaWitness.Std.MemModel.Bridge.LinearizeMT
public import IsaWitness.Std.MemModel.Bridge.ObsChainMT
public import IsaWitness.Std.MemModel.Bridge.RunMTStruct
public section
/-!
# AX-bridge export: concurrency (Lane CO)

Stage C1 (N user threads sharing one candidate execution, `Interface/RunMT`):
* `crossAgentForward_of_blocks`: `BlocksAtBoundariesMT` gives `CrossAgentForward`.
* `obs_chain_cycle_MT`: every cycle of every user thread observes the replay of its log from the
  chained sequential memory `memAt R i`, under `RealizesRunMT` + `Cat.Consistent` +
  `CrossAgentForward`.
* `run_userCycleSCRun_at_memAt_MT`: the Sail-cycle form of the above.

Stage C2 (run-level exclusives, `Interface/RunMTX`):
* `runMTX_multiPE`, `lxsx_run_atomic`: a successful store-exclusive byte reads, through its
  paired load-exclusive, from the immediate `co`-predecessor of its write.

Stage C3 (data-race freedom):
* `runMT_multiPE`: every N-thread realisation is a `DRFSC.MultiPEExec`.
* `drf_sc_run`: DRF-SC per N-thread run execution.
* `crossAgentForward_of_drf`: DRF plus an hb-compatible step order gives `CrossAgentForward`.
-/
