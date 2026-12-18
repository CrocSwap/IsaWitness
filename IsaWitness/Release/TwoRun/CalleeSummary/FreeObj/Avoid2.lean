/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_6 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 6)) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_7 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 7)) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_8 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word (idx 8)) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)


end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
