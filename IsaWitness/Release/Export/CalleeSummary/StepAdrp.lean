/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Adrp
/-!
# `Release.Export.CalleeSummary.StepAdrp`: the export of `Step.Adrp`

`Step.adrpX8Step`, `Step.adrpX8Keep`, `Step.adrpX8At` (`ADRP` at any trace index; C3 step 18),
re-exported for the callee summaries (rwcheck C14: a `TwoRun` module is shipped through an `Export`
module). Owned by its author, so the `CalleeSummary.Lib` umbrella (concurrency) is unchanged.
-/
