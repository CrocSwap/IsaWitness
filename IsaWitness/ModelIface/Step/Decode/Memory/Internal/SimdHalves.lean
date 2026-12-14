/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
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
public import IsaWitness.ModelIface.Core.Tools.Quiet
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ReadPlanCore
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem normalOrTaken_map {α β : Type} (f : α → β) {m : SailM α} {s : State}
    {P : α → State → Prop} (read : NormalOrTaken m s P) :
    NormalOrTaken (f <$> m) s (fun b t => ∃ a, b = f a ∧ P a t) := by
  rcases read with ⟨a, t, completed, h⟩ | ⟨t, fault⟩
  · exact Or.inl ⟨f a, t, by simp only [Functor.map, EStateM.map, completed], a, rfl, h⟩
  · exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, fault]⟩

private theorem read2_simdHalves_normal_or_taken {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD)
        (little : runVal (BigEndian acc.acctype) s = some false)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (Stable : State → Prop)
    (first : ∀ t, Frame s t →
      NormalOrTaken
          (AArch64_MemSingle_read__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ t, t.regs = s.regs → Stable t →
      NormalOrTaken (AArch64_MemSingle_read__1 (BitVec.addInt va 8) 8 acc
        (IsAligned__1 va (if pair then 8 else 16)) pair) t (fun _ u => u.regs = s.regs)) :
    NormalOrTaken (Mem_read__2 va 16 acc pair false) s (fun _ t => t.regs = s.regs) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have two : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) = true :=
    by
    rw [simd, h8]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [data.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_read__2
  dsimp only
  simp only [two, ite_true]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ f => f))) fun _ t f1 => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 16 * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((16 : Int) * 8))))) (fun _ _ f => f))) fun
        _ u f2 => ?_
  have beforeGate := f1.trans f2
  have gate : Runs (if !aligned then AArch64_UnalignedAccessFaults acc va 16 else pure false)
      u (fun flag next => flag = false ∧ Frame u next) :=
    readAlignGate scope data memory beforeGate.1 (aligned := aligned) (n := 16)
      (by rw [unordered]; intro h; cases h)
  refine normalOrTaken_bind (normalOrTaken_of_run gate) fun guard before result => ?_
  obtain ⟨rfl, frame⟩ := result
  simp only [Bool.false_eq_true, ite_false]
  have ready := beforeGate.trans frame
  refine normalOrTaken_bind (P := fun _ t => t.regs = s.regs) ?_ fun _ after finalRegs => ?_
  · refine normalOrTaken_bind (normalOrTaken_map _ (first before ready)) fun low midway lowPost =>
      ?_
    obtain ⟨_, _, midRegs, stable⟩ := lowPost
    refine normalOrTaken_bind (normalOrTaken_map _ (second midway midRegs stable)) fun high finish
        highPost => ?_
    obtain ⟨_, _, sameRegs⟩ := highPost
    exact Or.inl ⟨_, _, rfl, sameRegs⟩
  rw [data.be]
  have endian := LdstKit.bigEndian_run after
    (by rw [finalRegs]; exact scope.execEL0) (by rw [finalRegs]; exact scope.aarch64)
    (by rw [finalRegs]; exact scope.noA32) (by rw [finalRegs]; exact scope.aa64el0)
  have be : LdstKit.bigEnd after.regs = false := by rw [finalRegs]; exact hbe
  rw [be] at endian
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, LdstKit.BigEnd.bigEndState after, endian, rfl, rfl⟩ : Runs (BigEndian .AccessType_GPR)
      after (fun big t => big = false ∧ t = LdstKit.BigEnd.bigEndState after))) fun big finish
          result => ?_
  obtain ⟨rfl, rfl⟩ := result
  exact Or.inl ⟨_, _, rfl, (frame_bigEndState after).1.trans finalRegs⟩

private theorem set2_simdHalves_normal_or_taken {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (pair : Bool) (eightAligned : va.toNat % 8 = 0)
    (simd : acc.acctype = .AccessType_ASIMD)
        (little : runVal (BigEndian acc.acctype) s = some false)
    (v : BitVec 128) (Stable : State → Prop)
    (first : ∀ (value : BitVec 64) t, Frame s t →
      NormalOrTaken
          (AArch64_MemSingle_set__1 va 8 acc (IsAligned__1 va (if pair then 8 else 16)) pair value)
              t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ (value : BitVec 64) t, t.regs = s.regs → Stable t →
      NormalOrTaken (AArch64_MemSingle_set__1 (BitVec.addInt va 8) 8 acc
        (IsAligned__1 va (if pair then 8 else 16)) pair value) t (fun _ t => t.regs = s.regs)) :
    NormalOrTaken (Mem_set__2 va 16 acc pair false v) s (fun _ t => t.regs = s.regs) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have h8 : IsAligned__1 va 8 = true := isAligned1_of va 8 (by decide) eightAligned
  have two : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) = true :=
    by
    rw [simd, h8]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [two, ite_true]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have init := frame.trans draw
  have gate : Runs (if !aligned then AArch64_UnalignedAccessFaults acc va 16 else pure false)
      u (fun flag next => flag = false ∧ Frame u next) := by
    cases align : aligned
    · exact unalignedFaults_run scope store memory init.1
    · exact Runs.pure ⟨rfl, Frame.refl u⟩
  refine normalOrTaken_bind (normalOrTaken_of_run gate) fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false]
  have checked := init.trans alignFrame
  rw [store.be]
  have endian := LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTaken_bind (normalOrTaken_of_run
    (⟨false, LdstKit.BigEnd.bigEndState before, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) before (fun big t => big = false ∧ t =
          LdstKit.BigEnd.bigEndState
                                               before)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) (by rfl) rfl)) fun _ state same => ?_
  subst state
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.occ 1652) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.occ 1653) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  refine normalOrTaken_bind (first _ ready readyFrame) fun _ middle firstPost => ?_
  exact second _ middle firstPost.1 firstPost.2


theorem simdHalf_quantities {va : BitVec 64} (aligned : va.toNat % 8 = 0) :
    inQuantity16 va 8 ∧ inQuantity16 (BitVec.addInt va 8) 8 := by
  have isAligned8 : isAligned va (16 / 2) = true := by unfold isAligned; simpa using aligned
  exact ⟨inQuantity16_of_aligned (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) isAligned8,
    readSecond_quantity (n := 16) (Or.inr rfl) isAligned8⟩

theorem simdHalf_memPremises {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (memory : MemPremises s) (regs : t.regs = s.regs) : MemPremises t
        :=
  ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
    (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩

open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

private theorem readSimdHalf_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool)
    (quantity : inQuantity16 va 8) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntry s acc) :
    NormalOrTaken (AArch64_MemSingle_read__1 va 8 acc aligned pair) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine normalOrTaken_of_run (readSingleChunk_run aligned pair scope data memory width
      (fun _ => Or.inl rfl) quantity ?_ (by rw [unordered]; intro h; cases h))
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ordinary, bound, bytes⟩ :=
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ordinary, bound,
           fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact Or.inr
      (memSingleRead_fault_taken s va 8 acc aligned pair width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken scope data.data aligned faults entry))

/-- A 16-byte AdvSIMD load on an 8-byte boundary executes the two actual model reads.
The scope and RAM requirements for the second half apply after the first one completes. -/
theorem memRead2_simdHalves_normal_or_fault_regs {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s)
                             (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s
          (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee
              8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value final, Mem_read__2 va 16 acc pair false s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read__2 va 16 acc pair false s = .error (.User (.Error_ExceptionTaken ())) final
          :=
        by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := read2_simdHalves_normal_or_taken scope data memory pair eightAligned simd little
      unordered
    (fun t => ∃ low, ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t) ?_
        ?_
  case refine_1 =>
    intro t frame
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    rcases readSimdHalf_normal_or_fault here data (simdHalf_memPremises scope memory frame.1)
      simd aligned pair firstQuantity unordered
      (by rw [sameMem]; intro alt member pa attrs ng gp outcome
          obtain ⟨ordinary, wrap, bytes⟩ := firstBacking alt member pa attrs ng gp outcome
          exact ⟨ordinary, wrap, by
              unfold ReadBacked at bytes ⊢; simpa only [frame.2.1] using bytes⟩)
      (entry t frame.1) with ⟨val, u, completed, post⟩ | fault
    · rw [sameMem] at post
      have same : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, val, ReadPost.before frame post⟩
    · exact Or.inr fault
  case refine_2 =>
    intro t regs ⟨low, post⟩
    obtain ⟨here, backing⟩ := secondBacking low t post
    rcases readSimdHalf_normal_or_fault here data (simdHalf_memPremises scope memory regs)
      simd aligned pair secondQuantity unordered backing (entry t regs) with
          ⟨val, u, completed, post⟩ | fault
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
      exact Or.inl ⟨val, u, completed, same.trans regs⟩
    · exact Or.inr fault
  rcases raw with ⟨val, t, completed, regs⟩ | fault
  · exact Or.inl ⟨val, t, completed, regs⟩
  · exact Or.inr fault

theorem memRead2_simdHalves_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s)
                             (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          ReadBacked 8 pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ low t,
      ReadPost s
          (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee
              8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              ReadBacked 8 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value final, Mem_read__2 va 16 acc pair false s = .ok value final) ∨
      ∃ final, Mem_read__2 va 16 acc pair false s = .error (.User (.Error_ExceptionTaken ())) final
          :=
        by
  rcases memRead2_simdHalves_normal_or_fault_regs scope data memory pair eightAligned simd little
      unordered firstBacking secondBacking entry with ⟨value, final, completed, _⟩ | fault
  · exact Or.inl ⟨value, final, completed⟩
  · exact Or.inr fault


set_option maxHeartbeats 1000000 in
private theorem storeSimdHalf_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned pair : Bool) (value : BitVec 64)
    (pairAligned : pair = true → aligned = true) (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (entry : DataAbortEntry s acc) :
    NormalOrTaken (AArch64_MemSingle_set__1 va 8 acc aligned pair value) s
      (fun _ t => PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 value t) := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have good : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by
          rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases pair
    · refine normalOrTaken_of_run
        ((storeSingle_run (n := 8) aligned value scope store memory.lse2 memory.noMTE2
        width quantity good).mono ?_)
      intro _ t post
      obtain ⟨selected, member, p, a, ng, gp, ran, regs, mem, _, _, other⟩ := post
      exact ⟨selected, member, p, a, ng, gp, ran, regs, mem, other⟩
    · have h : aligned = true := pairAligned rfl
      subst aligned
      exact normalOrTaken_of_run (storePair_run (n := 8) value scope store memory.lse2 memory.noMTE2
        (.inl rfl) quantity good)
  · exact Or.inr (memSingleSet_fault_taken s va 8 acc aligned pair value width quantity
      memory.lse2 memory.noMTE2 (translateData_fault_taken scope store.gpr aligned faults entry))

/-- A 16-byte AdvSIMD store on an 8-byte boundary executes two actual model writes.
The second translation is scoped from the post-state of the first write. -/
theorem memSet2_simdHalves_normal_or_fault_regs {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s)
                         (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s
          (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee
              8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va 16 acc pair false value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have pairAligned : pair = true → aligned = true := by
    intro h
    subst pair
    exact isAligned1_of va 8 (by decide) eightAligned
  obtain ⟨firstQuantity, secondQuantity⟩ := simdHalf_quantities eightAligned
  have raw := set2_simdHalves_normal_or_taken scope store memory pair eightAligned simd little value
    (fun t => ∃ low, PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 low t) ?_
        ?_
  case refine_1 =>
    intro low t frame
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    rcases storeSimdHalf_normal_or_fault here store (simdHalf_memPremises scope memory frame.1)
      simd aligned pair low pairAligned firstQuantity (by rw [sameMem]; exact firstRam)
      (entry t frame.1) with ⟨out, u, completed, post⟩ | fault
    · rw [sameMem] at post
      obtain ⟨alt, member, pa, attrs, ng, gp, ok, regs, mem, choice, cycle, output, ptags⟩ := post
      exact Or.inl ⟨out, u, completed, regs.trans frame.1, low, alt, member, pa, attrs, ng, gp,
        ok, regs.trans frame.1, mem.trans (by rw [frame.2.1]), choice.trans frame.2.2.2.1,
        cycle.trans frame.2.2.2.2.1, output.trans frame.2.2.2.2.2.1, ptags.trans frame.2.2.2.2.2.2⟩
    · exact Or.inr fault
  case refine_2 =>
    intro high t regs ⟨low, post⟩
    obtain ⟨here, ram⟩ := secondRam low t post
    rcases storeSimdHalf_normal_or_fault here store (simdHalf_memPremises scope memory regs)
      simd aligned pair high pairAligned secondQuantity ram (entry t regs) with
          ⟨out, u, completed, post⟩ | fault
    · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
      exact Or.inl ⟨out, u, completed, same.trans regs⟩
    · exact Or.inr fault
  rcases raw with ⟨out, t, completed, regs⟩ | fault
  · cases out
    exact Or.inl ⟨t, completed, regs⟩
  · exact Or.inr fault

theorem memSet2_simdHalves_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (pair : Bool) (eightAligned : va.toNat % 8 = 0) (simd : acc.acctype = .AccessType_ASIMD)
    (little : runVal (BigEndian acc.acctype) s = some false) (value : BitVec 128)
    (firstRam : ∀ alt ∈ (translate c (memOf s)
                         (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (secondRam : ∀ low t,
      PairPost s
          (translate c (memOf s) (accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee
              8 low t →
      InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts, ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set__2 va 16 acc pair false value s = .ok () final) ∨
      ∃ final, Mem_set__2 va 16 acc pair false value s = .error (.User (.Error_ExceptionTaken ()))
          final :=
        by
  rcases memSet2_simdHalves_normal_or_fault_regs scope store memory pair eightAligned simd little
      value firstRam secondRam entry with ⟨final, completed, _⟩ | fault
  · exact Or.inl ⟨final, completed⟩
  · exact Or.inr fault

end IsaWitness.Std.Translate.Proof

end
