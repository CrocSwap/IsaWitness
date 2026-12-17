/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Code
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
/-! Trace steps 43-45: each word avoids the rebuild locations and `btLocs` (D2309 C3).
The two `ret` words avoid the rebuild locations only (`Step.RetBT` gives `BTYPE = 0`). -/
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_43 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 43)) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_44 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Step.StepFacts] : FormAvoidsOkPL @scallPT userPcall
        IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 44)) :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_45 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid (word (idx 45)) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
