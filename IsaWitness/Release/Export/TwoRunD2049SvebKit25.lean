/- SPDX-License-Identifier: Apache-2.0 -/
module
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
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.TwoRunCardJoinKit
public import IsaWitness.Release.Export.SveV1ClosedFacts
/-!
# `Release.Export.D2049.SvebKit25`: D2049 witnesses for the card progress rows (D2189 P1)

All at W11's real `ADD X0, X0, #0` cycle from `W11.st`: `w11Facts` is the hypothesis set
`CardW11.userCycle_w11` assembles (the `start_of_entry_W11` bundle's S3 hypotheses, scope and
retry facts, W11's quiet pending state, the fetched word 0x91000000 with its fetch scope, and
`FormRunOkAt` from `CardRegArm.regArm`). It witnesses `CardCore.progress_of_code`,
`CardCore.progress_core` (word pinned by `fetch_ok_of_reach`), `CardNoRetryG.progress_of_codeG`
and `CardJoinKit.userCycle_of_run` (export instance `SveV1Closed.I0`, `canon I0 hI0 =
fullInventory`; the run is W11's real cycle, which ends at EL0).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Release.Export.CardProgress
open IsaWitness.Release.Export.CardRegArm
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.SvebKit25
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance]
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The closed S3 V2 facts at `fullInventory`. -/
theorem s3Facts :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

end IsaWitness.Release.Export.D2049.SvebKit25
