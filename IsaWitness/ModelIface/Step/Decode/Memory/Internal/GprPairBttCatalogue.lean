/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarPairDecodeBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarPairMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairAlignedCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdpswNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairQuantity
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.CallFootprintCore
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.BigEndian
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.RL
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
    IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Stack, branch-target and memory outcomes for architectural GPR pair transfers. -/
structure GprPairBranchScope (context : State → Prop)
    (readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop)
    (signedBacking : BitVec 64 → AccessDescriptor → State → Prop) : Prop where
  bti : BranchBtiScope context
  bumpedBti : ∀ {form : Form} (s cut : State), cut.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s → TakenBtiEdge cut
  lse2 : ∀ s, context s → featureAt s.regs .FEAT_LSE2 = true
  stackEntry : ∀ {form : Form} (s t : State) (rn : BitVec 5), t.regs =
      (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s → LoadStackEntry rn
        (pairBaseState t)
  read : ∀ {form : Form} {t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    readBacking t va n acc → DataLoadAcc acc → acc.acctype = .AccessType_GPR →
    (acc.acqsc || acc.acqpc || acc.relsc) = false → (n = 8 ∨ n = 16) →
    (∃ value final, Mem_read__2 va n acc true false t = .ok value final) ∨
      ∃ final, Mem_read__2 va n acc true false t = .error (.User (.Error_ExceptionTaken ())) final
  write : ∀ {form : Form} {t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    writeBacking t va n acc → StoreAcc acc → acc.acctype = .AccessType_GPR →
    ∀ value : BitVec (n * 8), (n = 8 ∨ n = 16) →
    (∃ final, Mem_set__2 va n acc true false value t = .ok () final) ∨
      ∃ final, Mem_set__2 va n acc true false value t = .error (.User (.Error_ExceptionTaken ()))
          final
  signedRead : ∀ {form : Form} {t : State} {va : BitVec 64} {acc : AccessDescriptor}
    (s : State), t.regs = (loadDecodeState form [] s).regs →
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    signedBacking va acc t → acc.acctype = .AccessType_GPR → DataLoadAcc acc →
    (acc.acqsc || acc.acqpc || acc.relsc) = false → SignedPairReadReady va acc t

theorem pairTransfer_regs (s : State) (rn : BitVec 5) :
    (if rn.toNat = 31 then spCheckState (pairBaseState s) else pairBaseState s).regs = s.regs := by
  split
  · exact pairSpState_regs s
  · exact pairBaseState_regs s

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {signedBacking : BitVec 64 → AccessDescriptor → State → Prop}

open Forms.LoadStore.LdpOffset in
theorem ldpOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpEntryState x s
  have cutRegs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpEntryState
    split
    · exact IsaWitness.Std.Regime.bump_regs _ _
    · rfl
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpOffset_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_ ?_
  · dsimp only
    intro ordinary
    unfold PairLoadReady
    dsimp only
    intro spOK
    let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
    have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
    have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
    have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
    exact configuration.read s regs ready step.off encoding matched (backing ordinary spOK) data gpr
        rfl
      (by unfold dsz; split <;> decide)
  · exact configuration.bumpedBti s cut cutRegs ready step.off encoding matched


open Forms.LoadStore.StpOffset in
theorem stpOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := loadDecodeState form [] s
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpOffset_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn rfl ready step.off encoding matched) ?_
    (configuration.bti [] s ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairStoreReady
  dsimp only
  intro spOK
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 baseRead
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = cut.regs :=
    (frame_bigEndState sampled).1.trans (pairTransfer_regs cut x.Rn)
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope ordinary spOK) acc gpr _
    (by unfold dsz; split <;> decide)


open Forms.LoadStore.LdpPost in
theorem ldpPost_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPost_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready step.off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready step.off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPre in
theorem stpPre_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPre_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)
open Forms.LoadStore.LdpPre in
theorem ldpPre_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPre_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready step.off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready step.off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPost in
theorem stpPost_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPost_btt x s ready step lse
    (configuration.stackEntry s cut x.Rn cutRegs ready step.off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready step.off encoding matched)
  intro rtU
  dsimp only
  intro ordinary
  unfold PairIndexStoreReady
  dsimp only
  intro spOK value
  let baseRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  let sampled := bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead)
  let atWrite := bigEndState sampled
  have regs : atWrite.regs = before.regs :=
    (frame_bigEndState sampled).1.trans
      ((pairStoreDataState_regs x.Rn x.Rt x.Rt2 rtU baseRead).trans
       ((pairTransfer_regs cut x.Rn).trans cutRegs))
  have gpr : (pairStoreAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have acc : StoreAcc (pairStoreAccess (tc x) cut) :=
    ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.write s regs ready step.off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.LdpswOffset in
theorem ldpswOffset_branch_btt {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) (x : Fields)
        (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        signedBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpswEntryState x s
  have regs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpswEntryState
    split <;> rfl
  have cutState : cut = BtiStep.bumpsState (if ovLDP x then [1197] else [])
      {s with regs := Register.SEE.set form.seeIndex s.regs} := by
    unfold cut ldpswEntryState loadDecodeState
    split <;> rfl
  have bti : TakenBtiEdge cut := by
    rw [cutState]
    exact configuration.bti (if ovLDP x then [1197] else []) s ready step.off encoding matched
  refine ldpswOffset_btt x s ready step
      (configuration.stackEntry s cut x.Rn regs ready step.off encoding matched) ?_ bti
  dsimp only
  intro ordinary base before selected
  have regsBefore := (selected.regs.trans (pairBaseState_regs cut)).trans regs
  exact configuration.signedRead s regsBefore ready step.off encoding matched
    (backing ordinary base before selected) rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl


@[expose] def indexedPairBranchForms
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdpPost.form Forms.LoadStore.LdpPost.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpPre.form Forms.LoadStore.StpPre.encode _
      (fun real _ x s ready step latch configured backing =>
      stpPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdpPre.form Forms.LoadStore.LdpPre.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpPre_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpPost.form Forms.LoadStore.StpPost.encode _
      (fun real _ x s ready step latch configured backing =>
      stpPost_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.LdpswOffset.form Forms.LoadStore.LdpswOffset.encode _
      (fun real _ x s ready step latch configured backing =>
      ldpswOffset_branch_btt (real := real) configuration x s ready step latch configured backing)
]

@[expose] def offsetPairBranchForms
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.LoadStore.LdpOffset.form Forms.LoadStore.LdpOffset.encode
    (fun x s => let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + Forms.LoadStore.LdpOffset.offset x)
            (pbytes2 (Forms.LoadStore.LdpOffset.dsz x))
                (pairLoadAccess (Forms.LoadStore.LdpOffset.tc x) cut))
    (fun real _ x s ready step latch configured backing =>
      ldpOffset_branch_btt (real := real) configuration x s ready step latch configured backing),
  scopedBranchForm Forms.LoadStore.StpOffset.form Forms.LoadStore.StpOffset.encode
    (fun x s => let cut := loadDecodeState Forms.LoadStore.StpOffset.form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + Forms.LoadStore.StpOffset.offset x)
            (pbytes2 (Forms.LoadStore.StpOffset.dsz x))
                (pairStoreAccess (Forms.LoadStore.StpOffset.tc x) cut))
    (fun real _ x s ready step latch configured backing =>
      stpOffset_branch_btt (real := real) configuration x s ready step latch configured backing)
]

end IsaWitness.Std.UserView.Decode
end
