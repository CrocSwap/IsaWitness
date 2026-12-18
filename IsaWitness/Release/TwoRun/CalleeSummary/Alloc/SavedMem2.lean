/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedLocs
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem zav_22 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (avoidLocs ++ zLocs) (word 22) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zav_23 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (avoidLocs ++ zLocs) (word 23) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zav_24 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (avoidLocs ++ zLocs) (word 24) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem zav_25 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (avoidLocs ++ zLocs) (word 25) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
