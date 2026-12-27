/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCardCore
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.Release.Export.CanonDraws
public import IsaWitness.Release.Export.EntryFetchCfg
public import IsaWitness.Release.Export.FetchBackedDefs
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Step
public import IsaWitness.Release.Export.MemModelLinearizeCarrier
public import IsaWitness.Release.Export.MemModelLinearizeCarrierFacts
public import IsaWitness.Release.Export.MemModelLinearizeOb
public import IsaWitness.Release.Export.MemModelObsChain
public import IsaWitness.Release.Export.MemModelObsChainOutside
public import IsaWitness.Release.Export.MemModelRunB
public import IsaWitness.Release.Export.MemModelRunObservation
public import IsaWitness.Release.Export.MemModelRunTrace
public import IsaWitness.Release.Export.MemModelSideFlagsOnly
public import IsaWitness.Release.Export.S3RebuildDefsFacts
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebReachFrame
public import IsaWitness.Release.Export.SvebSiteFrameFacts
public import IsaWitness.Release.Export.SvebStepHyps
public import IsaWitness.Release.Export.TwoRunCardProgress
public import IsaWitness.Release.Export.Walk.Ready
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionData.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecEnd
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecIface
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRead
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecRun
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.ExecSC
public import IsaWitness.Std.MemModel.Bridge.Export.InstructionFacts.Trace
public import IsaWitness.Std.MemModel.Interface.Run
public import IsaWitness.Std.MemModel.Interface.RunB7
public import IsaWitness.Std.MemModel.Interface.RunFacts
public import IsaWitness.Std.MemModel.Interface.Thread
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.S3Rebuild
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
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

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
/-- Turn the form-specific execution arm into an actual successful cycle. -/
theorem Ready.progress {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (arm : FormRunOkAt Rat fullInventory (seeReset s) w) :
    ∃ t, UserCycle Rat fullInventory s t := by
  haveI := IsaWitness.Export.S3Fetch.facts
  haveI := IsaWitness.Release.Export.FormInventory.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  obtain ⟨c, acc, f, B⟩ := r.start
  have H := B.H
  have hIn : InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases H.tr <;> assumption
  have al : (seeReset s).regs._PC.toNat % 4 = 0 := by
    change s.regs._PC.toNat % 4 = 0
    rw [r.atPC]; exact r.aligned
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, al,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  obtain ⟨b0, b1, b2, b3, eq, code⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    change fetchWord? (seeReset s) s.regs._PC = some w
    rw [r.atPC, ← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code
  exact progress_of_code H B.hcs B.hWR B.hRS r.quiet w
    fw sc arm nr (fun _ _ h => h)

end IsaWitness.Release.Export.Walk
end
