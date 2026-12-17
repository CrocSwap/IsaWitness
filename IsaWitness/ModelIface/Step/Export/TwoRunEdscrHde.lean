/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeTranslate
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrPipe

/-!
# [X] `ModelIface.Step.Export.TwoRunEdscrHde`: `EDSCR`-overlay independence of fetch queries

Re-exports `EdscrHdeEq`, `edscrNonHalted`, `cfgAt_edscrHdeEq`, `ifetchAcc_edscrHdeEq`,
`inScope_edscrHdeEq` and `edscrHdeEq_pipe` for `Release.TwoRun.FetchReadyPre` (`FetchReady` kept
by the cycle prefix's `EDSCR.PipeAdv` write).
-/

public section
namespace IsaWitness.ModelIface.Step.Export.TwoRunEdscrHde
export IsaWitness.ModelIface.Step.TwoRun.WalkCongr (EdscrHdeEq edscrNonHalted cfgAt_edscrHdeEq
  ifetchAcc_edscrHdeEq inScope_edscrHdeEq edscrHdeEq_pipe)
end IsaWitness.ModelIface.Step.Export.TwoRunEdscrHde
