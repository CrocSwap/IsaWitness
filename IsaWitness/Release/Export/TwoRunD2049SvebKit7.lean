/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit7Defs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.FormSchema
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
public import IsaWitness.Release.Export.BttKeep
public import IsaWitness.Release.Export.SvebUserKeptProj
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebRetArm
public import IsaWitness.Release.Export.SvebStepHyps
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.SvebBtypeEndFacts
/-!
# IsaWitness.Release.Export.D2049.SvebKit7: D2049 joint witnesses (D2189), batch 7

Generic rows at trivial instances (a one-instruction line, identical register files) and the
cycle rows at the concrete readable start `W11.st` (word `0x91000000`, `ADD X0, X0, #0`):
its S3 bundle (`L1CycleStartPremises357S` from `chip`, `maintained`, `code`, `run`), its
mapped fetch (`S3Fetch.Facts.s4_fetchInstr_mapped`) and its user cycle (`CardW11`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.SvebM1b
namespace IsaWitness.Release.Export.D2049.SvebKit7
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Release
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.FormInventory (fullInventory)

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-! ## Generic rows -/

/-! ## The S3 bundle and the fetch at `W11.st` -/

theorem w_ret_bti_witness : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧ IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧ s4_fetchInstr_stmt := by
  haveI := IsaWitness.Export.S3Fetch.facts
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    IsaWitness.Export.S4.s4_fetchInstr⟩

/-! ## The user cycle from `W11.st` -/

end IsaWitness.Release.Export.D2049.SvebKit7
