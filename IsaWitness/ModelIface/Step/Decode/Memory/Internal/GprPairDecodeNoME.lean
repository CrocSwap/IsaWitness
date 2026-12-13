/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.GprPairBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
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
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
    IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

variable {context : State → Prop}
    {readBacking writeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}
    {signedBacking : BitVec 64 → AccessDescriptor → State → Prop}

open Forms.LoadStore.LdpOffset in
private theorem ldpOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : let cut := ldpEntryState x s
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := ldpEntryState x s
  have cutRegs : cut.regs = (loadDecodeState form [] s).regs := by
    unfold cut ldpEntryState
    split
    · exact IsaWitness.Std.Regime.bump_regs _ _
    · rfl
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpOffset_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_ ?_
  · dsimp only
    intro ordinary
    unfold PairLoadReady
    dsimp only
    intro spOK
    let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
    have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
    have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
    have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
    exact configuration.read s regs ready off encoding matched (backing ordinary spOK) data gpr rfl
      (by unfold dsz; split <;> decide)
  · exact configuration.bumpedBti s cut cutRegs ready off encoding matched


open Forms.LoadStore.StpOffset in
private theorem stpOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := loadDecodeState form [] s
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 baseRead)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let cut := loadDecodeState form [] s
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpOffset_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn rfl ready off encoding matched) ?_
    (configuration.bti [] s ready off encoding matched)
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
  exact configuration.write s regs ready off encoding matched (scope ordinary spOK) acc gpr _
    (by unfold dsz; split <;> decide)


open Forms.LoadStore.LdpPost in
private theorem ldpPost_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead base (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPost_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPre in
private theorem stpPre_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite (base + offset x) (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPre_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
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
  exact configuration.write s regs ready off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)
open Forms.LoadStore.LdpPre in
private theorem ldpPre_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        readBacking atRead (base + offset x) (pbytes2 (dsz x)) (pairLoadAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let early := indexedEodState 1208 (ovWB x) before
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) before
  have cutRegs := pairIndexLoadEntry_regs (ovWB x) (ovLDP x) before
  have earlyRegs := indexedEodState_regs 1208 (ovWB x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine ldpPre_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s early earlyRegs ready off encoding matched)
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
  dsimp only
  intro ordinary
  unfold PairIndexLoadReady
  dsimp only
  intro spOK
  let atRead := if x.Rn.toNat = 31 then spCheckState (pairBaseState cut) else pairBaseState cut
  have regs := (pairTransfer_regs cut x.Rn).trans cutRegs
  have gpr : (pairLoadAccess (tc x) cut).acctype = .AccessType_GPR := rfl
  have data : DataLoadAcc (pairLoadAccess (tc x) cut) := ⟨.inl gpr, rfl, rfl, rfl, rfl, rfl⟩
  exact configuration.read s regs ready off encoding matched (scope ordinary spOK) data gpr rfl
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.StpPost in
private theorem stpPost_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking)
    (x : Fields) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (scope : ∀ (rtU : Bool), let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      let atBase := pairBaseState cut
      let baseRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then baseRead.regs.SP_EL0 else rd64 x.Rn baseRead.regs
      let atWrite := bigEndState (bumpState 4459 (pairStoreDataState x.Rn x.Rt x.Rt2 rtU baseRead))
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
        writeBacking atWrite base (pbytes2 (dsz x)) (pairStoreAccess (tc x) cut)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let before := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) before
  have cutRegs := indexedEodState_regs 1209 (ovST x) before
  have lse : featureAt s.regs .FEAT_LSE2 = true :=
    configuration.lse2 s matched
  refine stpPost_noME x s ready off lse
    (configuration.stackEntry s cut x.Rn cutRegs ready off encoding matched) ?_
    (configuration.bumpedBti s cut cutRegs ready off encoding matched)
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
  exact configuration.write s regs ready off encoding matched (scope rtU ordinary spOK) acc gpr
      value
    (by unfold dsz; split <;> decide)

open Forms.LoadStore.LdpswOffset in
private theorem ldpswOffset_branch_noME {real : Type} [SailReal real]
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) (x : Fields)
        (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        signedBacking (base + offset x) (pairLoadAccess (tc x) cut) before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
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
    exact configuration.bti (if ovLDP x then [1197] else []) s ready off encoding matched
  refine ldpswOffset_noME x s ready off
      (configuration.stackEntry s cut x.Rn regs ready off encoding matched) ?_ bti
  dsimp only
  intro ordinary base before selected
  have regsBefore := (selected.regs.trans (pairBaseState_regs cut)).trans regs
  exact configuration.signedRead s regsBefore ready off encoding matched
    (backing ordinary base before selected) rfl ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl


theorem indexedPairForms_noModelError
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    ∀ row ∈ indexedPairBranchForms configuration, row.NoModelError := by
  unfold indexedPairBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpPre_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpPost_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpswOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

theorem offsetPairForms_noModelError
    (configuration : GprPairBranchScope context readBacking writeBacking signedBacking) :
    ∀ row ∈ offsetPairBranchForms configuration, row.NoModelError := by
  unfold offsetPairBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldpOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact stpOffset_branch_noME (real := real) configuration x s ready off latch cfg backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
