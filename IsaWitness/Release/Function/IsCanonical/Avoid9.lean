/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebLdpAvoid
public import IsaWitness.Release.Export.SvebRetAvoid
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.AvoidBl
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem hav_42 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 42) :=
  formAvoidsOkPL_ret (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hav_46 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 46) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem hav_47 : FormAvoidsOkPL @scallPT userPcall IsaWitness.Release.Export.L6Retry.fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (word 47) :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

end IsaWitness.Release.Function.IsCanonical
