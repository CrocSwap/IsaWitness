/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CalleeSummary.Push.SpecX
public import IsaWitness.Release.Export.CalleeSummary.Push.Summary
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Alias
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HeapWit
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Holds
/-!
# `Release.Export.CalleeSummary.Push.Lib`: the C1 push summary library (D2309)

Imports only. The push interface is `Push.SpecX` (`FastX`, `SharedX`, `PushedX`, the open slow
paths) and `Push.Summary` (`Region`, `Pre`, `Footprint`, `summary`). The library, in
`Release.TwoRun.CalleeSummary.Push`:
- `holds` (module `Holds`): C1 `Holds` for push. It is LIBRARY, NOT CITABLE: its
  hypotheses are witnessed only at the heap level (`HeapWit.heapWit`, a hand-built heap on an
  abstract machine); a Sail-state witness at a push image comes with the callRule caller image
  (W4/Waypoint).
- `Alias`: a borrowed alias of the target makes the retired `Push.Pushed` false.
- `HeapWit.heapWit`: the heap pre is jointly satisfiable and `pushed_core` reaches the post.
-/
