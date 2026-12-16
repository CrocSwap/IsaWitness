/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.ProfileOff
public import IsaWitness.ModelIface.Step.TwoRun.PmuRetired

/-!
# [X] `ModelIface.Step.Export.TwoRunProfileOff`: branch profiling calls with profiling off (M3)

Re-exports `ModelIface.Step.TwoRun.ProfileOff` (register predicate `ProfOffR`, the `Quiet` and
draw-state facts for `SPEBranch` and `BRBEBranch`) for `Release.TwoRun.RetOff`, and
`ModelIface.Step.TwoRun.PmuRetired` (`pmuInstRetired_choice_agree`, CT0 O6).
-/
