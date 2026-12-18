/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AvoidBl
/-!
# `Release.Function.IsCanonical.Avoid5`: segment B's avoid facts (I3b)

`hav_k` for words 26 to 30: closed `decide +kernel`
checks, split for the per-run budget.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_26 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 26) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_27 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 27) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_28 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 28) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_29 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 29) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_30 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 30) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end IsaWitness.Release.Function.IsCanonical
