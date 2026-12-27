/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit9Defs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.TakenRegsFP
public import IsaWitness.Cycle.Export.S3Census
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserCycleSplitP
public import IsaWitness.Cycle.Interface.UserCycleSplitPL
public import IsaWitness.Forms.Export.InstructionData.AddSubImm.Data
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Export.S4
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Step.Export.MappedWitness
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.CycleKeepsUserOkFacts
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Release.Export.ExcCallOkFacts
public import IsaWitness.Release.Export.KitL1Prog
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.RetryScope357
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SvebSiteMemFacts
public import IsaWitness.Release.Export.TwoRunCardCore
public import IsaWitness.Release.Export.TwoRunCardProgress
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Release.Export.SvebStepHyps
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebBtypeEndFacts
public import IsaWitness.Release.Export.CanonDraws
/-!
# IsaWitness.Release.Export.D2049.SvebKit9: D2049 joint witnesses (D2189), batch 9

`hend_of` / `kit_hend_of` at the concrete readable start `W11.st` (word `0x91000000`, `ADD X0,
X0, #0`), generic in the real carrier under the `Laws` allowlist. The S3 bundle is
`start_of_entry_W11`'s `Start`; the cycle is `CardW11.userCycle_w11` (its `__TopLevel` run and
its `.instr` outcome, the exception outcome being excluded by the cycle itself); the executed
word is the code word (`fetch_ok_of_reach`); the program run is `ok` by the ADD arm
(`CardRegArm.regArm`, as in `CardW11`).
-/
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall_at_exec)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (retryScopePT runScopePT)
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CanonDraws
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardRegArm
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.D2049.SvebKit9
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Release
open ArmFull ArmFull.Functions
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.FormInventory (fullInventory)

theorem hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 = 0x91000000#32 := by decide

theorem av_bt : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT
    IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall fullInventory
    (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++
      IsaWitness.Release.Export.SvebM1b.btLocs)
    (codeWord 0x00#8 0x00#8 0x00#8 0x91#8) := by
  rw [hw]
  exact IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_of_checkL (by decide +kernel)
    (IsaWitness.Release.Export.SvebM1b.calls_of_btiL (by decide +kernel))

theorem eret : (codeWord 0x00#8 0x00#8 0x00#8 0x91#8).extractLsb' 12 20 ≠
    IsaWitness.Release.Export.SvebM1b.eretTop := by
  rw [hw]; decide

end IsaWitness.Release.Export.D2049.SvebKit9
