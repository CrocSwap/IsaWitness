/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryCrossTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryLoadTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryStoreTerminal
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedChunk
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.OrderedMemory
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime
    IsaWitness.Std.LdstKit
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Std.UserView.Decode
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

theorem alignmentAbort_taken_with_terminal {terminal : State → Prop} {s : State}
    (acc : AccessDescriptor) (va : BitVec 64) (noLs64 : acc.ls64 = false)
    (entry : DataAbortEntryWith terminal s acc) :
    ∃ final, (AlignmentFault acc >>= AArch64_Abort va) s = .error (.User (.Error_ExceptionTaken ()))
        final ∧ terminal final :=
      by
  obtain ⟨fault, before, record, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  obtain ⟨final, taken, ended⟩ := entry va fault before shape access frame.1
  exact ⟨final, (bind_okS record).trans taken, ended⟩

private theorem memRead2_alignmentFault_taken_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (pair highFirst : Bool)
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ final, Mem_read__2 va n acc pair highFirst s = .error (.User (.Error_ExceptionTaken ())) final
        ∧ terminal final :=
      by
  let Taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
  change Taken (Mem_read__2 va n acc pair highFirst s)
  unfold Mem_read__2
  dsimp only
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  obtain ⟨final, taken, ended⟩ :=
    alignmentAbort_taken_with_terminal acc va noLs64 (entry cut (ready.trans cutFrame).1)
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩

theorem memRead_alignmentFault_taken_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (guard : alignmentAbortGuard s va n acc false)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
        :=
      by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨t, taken, ended⟩ :=
    memRead2_alignmentFault_taken_with_terminal false false guard noLs64 entry
  exact ⟨t, by simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, taken], ended⟩

theorem memSet2_alignmentFault_taken_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (pair highFirst : Bool) (value : BitVec (n * 8))
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    ∃ final, Mem_set__2 va n acc pair highFirst value s = .error (.User (.Error_ExceptionTaken ()))
        final ∧ terminal final :=
      by
  let Taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
  change Taken (Mem_set__2 va n acc pair highFirst value s)
  unfold Mem_set__2
  dsimp only
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  obtain ⟨final, taken, ended⟩ :=
    alignmentAbort_taken_with_terminal acc va noLs64 (entry cut (ready.trans cutFrame).1)
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩

private theorem orderedAtomicChoice_with_terminal {terminal : State → Prop} (va : BitVec 64)
    (ad : AddressDescriptor) (acc : AccessDescriptor)
    (aligned pair seed : Bool) (s : State)
        (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (transferAtomic va ad acc aligned pair seed) s
        (fun v t => v = true ∧ Frame s t) :=
      by
  unfold transferAtomic
  simp only [ordered, ite_true]
  split
  · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩
  · cases aligned
    · simp only [Bool.not_false, ite_true, bind_assoc]
      have chooses : FrameOk (ConstrainUnpredictableBool .Unpredictable_MISALIGNEDATOMIC) := by
        unfold ConstrainUnpredictableBool
        exact FrameOk.bind (FrameOk.occ 514) FrameOk.undefBool
      refine normalOrTakenWith_bind
          (normalOrTakenWith_of_run (Runs.frameOk chooses (fun _ _ f => f))) fun permit cut frame =>
              ?_
      cases permit
      · simp only [Bool.not_false, ite_true, pure_bind]
        obtain ⟨final, taken, ended⟩ :=
          alignmentAbort_taken_with_terminal acc va noLs64 (entry cut frame.1)
        exact .inr
            ⟨final, by rw [← bind_assoc]; exact IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken, ended⟩
      · exact Or.inl ⟨true, cut, rfl, rfl, frame⟩
    · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩

private theorem readOrderedChunk_okTranslation_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool)
    (I : InScope s va acc c)
        (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        (∀ i < n, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome))
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (abort : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  unfold AArch64_MemSingle_read__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) (fun label => FrameOk.map _ (FrameOk.undefBvAt label _)))
    (fun _ _ f => f))) fun initial v entry => ?_
  have J := inScope_same_regs_mem I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : HaveLSE2Ext () v = .ok true v := by unfold HaveLSE2Ext; rw
      [Exception.isFeatureImplemented_run, entry.1, M.lse2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨true, v, lse, rfl,
      rfl⟩ : Runs (HaveLSE2Ext ()) v (fun b t => b = true ∧ t = v))) fun _ t enabled => ?_
  obtain ⟨rfl, fixed⟩ := enabled
  subst t
  simp only [ite_true]
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  have allIn : AllInAlignedQuantity va n 16 v = .ok true v := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ v = .ok () v by rw [le]; rfl)]
    exact congrArg (fun b => EStateM.Result.ok b v) quantity
  have mte : HaveMTE2Ext () v = .ok false v := by unfold HaveMTE2Ext; rw
      [Exception.isFeatureImplemented_run, entry.1, M.noMTE2]
  -- The three prefixes read the quantity, MTE enable, and translation in sequence.
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨true, v, allIn,
                Runs.assert rfl rfl⟩ : Runs _ v (fun _ t => t = v))) fun _ t same => ?_
  subst t
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨false, v, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) v
          (fun b t => b = false ∧ t = v)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (translateAddress J (data.elim Or.inl (fun h => Or.inr (Or.inr h))) aligned _)) fun ad
    translated proof => ?_
  obtain ⟨alt, member, events, agrees, walk, _⟩ := proof
  simp only [hmem] at member
  obtain ⟨pa, attrs, ng, gp, success, regular, noWrap, present⟩ := allGood alt member
  rw [success] at agrees
  obtain ⟨_, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf v) (accessOf acc aligned) va) v = v := by
    unfold leafBase
    split
    · exact regsAt_data (by rcases data with h | h <;> rw [h] <;> rfl) _ _
    · rfl
  rw [dataBase] at walk
  have walkS : FrameUpd c.ee s translated events alt.update := by
    simpa only [List.nil_append] using entry.ev.then_upd walk
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walkS.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walkS.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ite_false]
  have tme : HaveTME () translated = .ok (featureAt translated.regs .FEAT_TME) translated :=
    by rw [HaveTME, feature_run]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (⟨_, _, tme,
                                  rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t
                                  same => ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated =
      .ok false translated := by
    rw [bind_okS (show HaveMTE2Ext () translated = .ok false translated by rw
                  [HaveMTE2Ext, feature_run, noTags])]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, query, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  have spe : readReg Register.SPESampleInFlight translated = .ok false translated :=
    congrArg (fun b => EStateM.Result.ok b translated) quiet
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, spe, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed before atomicDraw
    => ?_
  have regs := atomicDraw.1.trans walkS.1
  refine normalOrTakenWith_bind
      (orderedAtomicChoice_with_terminal va ad acc aligned false seed before ordered I.plain.2.2.2.1
    (fun t same => abort t (same.trans regs))) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun initStatus ready
    statusDraw => ?_
  have whole := walkS.then_frame ((atomicDraw.trans atomicFrame).trans statusDraw)
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by rw [actualPA];
      exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    exact fun i hi => Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have noPair : (false : Bool) = true → n = 8 ∨ n = 16 := fun h => False.elim (Bool.false_ne_true h)
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned false true
      initStatus initial
    bound noPair (actualPA ▸ noWrap) actualRegular actualPresent
  change NormalOrTakenWith terminal
      (readSinglePhysical ad n acc aligned false true initStatus initial) ready _
  rw [transferRead_eq _ _ _ _ _ _ _ _ bound noPair]
  refine normalOrTakenWith_of_run (transfer.mono fun result final ⟨frame, bytes⟩ => ?_)
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1,
          frame.mem.trans whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes

private theorem storeOrderedChunk_okTranslation_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool) (value : BitVec (n * 8))
    (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (abort : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) :=
        by
  unfold AArch64_MemSingle_set__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  have lse : HaveLSE2Ext () s = .ok true s := by unfold HaveLSE2Ext; rw
      [Exception.isFeatureImplemented_run, M.lse2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨true, s, lse, rfl,
      rfl⟩ : Runs (HaveLSE2Ext ()) s (fun b t => b = true ∧ t = s))) fun _ t enabled => ?_
  obtain ⟨rfl, fixed⟩ := enabled
  subst t
  simp only [ite_true]
  have le : ((n : Int) ≤b 16) = true := by rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  have allIn : AllInAlignedQuantity va n 16 s = .ok true s := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ s = .ok () s by rw [le]; rfl)]
    exact congrArg (fun b => EStateM.Result.ok b s) quantity
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨true, s, allIn,
                Runs.assert rfl rfl⟩ : Runs _ s (fun _ t => t = s))) fun _ t same => ?_
  subst t
  have mte : HaveMTE2Ext () s = .ok false s := by unfold HaveMTE2Ext; rw
      [Exception.isFeatureImplemented_run, M.noMTE2]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.bind ⟨false, s, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) s
          (fun b t => b = false ∧ t = s)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (translateAddress I (.inl gpr) aligned _))
    fun ad translated result => ?_
  obtain ⟨alt, member, events, agrees, walked, accesses⟩ := result
  obtain ⟨pa, attrs, ng, gp, outcome, ordinary, noWrap⟩ := allGood alt member
  rw [outcome] at agrees
  obtain ⟨_, status, actualPA, _, _⟩ := agrees
  have noFault : IsFault ad = false := by unfold IsFault; rw [status]; rfl
  have dataBase : leafBase acc (translate c (memOf s) (accessOf acc aligned) va) s = s := by
    unfold leafBase
    split
    · exact regsAt_data (by rw [gpr]; rfl) _ _
    · rfl
  rw [dataBase] at walked
  have noTags : featureAt translated.regs .FEAT_MTE2 = false := walked.1 ▸ M.noMTE2
  have quiet : Register.SPESampleInFlight.get translated.regs = false := walked.1 ▸ I.noSPE
  simp only [noFault, Bool.false_eq_true, ite_false]
  have tme : HaveTME () translated = .ok (featureAt translated.regs .FEAT_TME) translated :=
    by rw [HaveTME, feature_run]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (⟨_, _, tme,
                                  rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t
                                  same => ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated =
      .ok false translated := by
    rw [bind_okS (show HaveMTE2Ext () translated = .ok false translated by rw
                  [HaveMTE2Ext, feature_run, noTags])]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, query, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  have spe : readReg Register.SPESampleInFlight translated = .ok false translated :=
    congrArg (fun b => EStateM.Result.ok b translated) quiet
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨_, _, spe, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun _ before statusDraw =>
    ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed stage atomicDraw =>
    ?_
  have regs := atomicDraw.1.trans (statusDraw.1.trans walked.1)
  refine normalOrTakenWith_bind
      (orderedAtomicChoice_with_terminal va ad acc aligned false seed stage ordered I.plain.2.2.2.1
    (fun t same => abort t (same.trans regs))) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  simp only [ite_true]
  have whole := walked.then_frame ((statusDraw.trans atomicDraw).trans atomicFrame)
  have npos : 0 < n := by omega
  have outside := ordinary 0 npos
  rw [Nat.add_zero, ← actualPA] at outside
  have address : ad.paddress.address.toNat >>> 16 ≠ GIC_BASE.toNat ∧
      ad.paddress.address.toNat >>> 16 ≠ UART_BASE.toNat := by
    unfold isMMIO at outside
    simpa only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] using outside
  have gic : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) GIC_BASE)).toNat =
      GIC_BASE.toNat := by decide
  have uart : (Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)).toNat =
      UART_BASE.toNat := by decide
  have notGic := slice_ne ad.paddress.address _ (by rw [gic]; exact address.1)
  have notUart := slice_ne ad.paddress.address _ (by rw [uart]; exact address.2)
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (physMemWrite_run ad n acc _ chosen
    (by rw [notGic, Bool.and_false]) notUart)) fun ret final written => ?_
  obtain ⟨ok, mem, regs, choice, cycles, output, tg, evt, log, shape⟩ := written
  simp only [ok, Bool.false_eq_true, ite_false]
  have eventsEq : final.events.toList = s.events.toList ++ (events ++ [evt]) := by
    rw [log, Array.toList_push, whole.2.2.1, List.append_assoc]
  refine Or.inl
      ⟨(), final, rfl, alt, member, pa, attrs, ng, gp, outcome, regs.trans whole.1, ?_, ?_, ?_,
    choice.trans whole.2.2.2.1, cycles.trans whole.2.2.2.2.1, output.trans whole.2.2.2.2.2.1,
    tg.trans whole.2.2.2.2.2.2⟩
  · rw [mem, whole.2.1, actualPA]
  · left
    rw [eventsEq, ← Array.length_toList, List.drop_left, memAccesses_append, accesses, shape,
        actualPA]
  · rw [eventsEq, ← Array.length_toList, List.take_left]

theorem atomicReadChunk_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
        (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
      ∃ t, AArch64_MemSingle_read__1 va n acc aligned false s = .error
          (.User (.Error_ExceptionTaken ())) t ∧ terminal t :=
        by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine readOrderedChunk_okTranslation_with_terminal aligned scope data memory width quantity ?_
      ordered entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa
        attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound,
           fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr
      (memSingleRead_fault_taken_with_terminal terminal s va n acc aligned false width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_with_terminal scope data aligned faults (entry s rfl)))

theorem atomicStoreChunk_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) ∨
      ∃ t, AArch64_MemSingle_set__1 va n acc aligned false value s = .error
          (.User (.Error_ExceptionTaken ())) t ∧ terminal t :=
        by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine storeOrderedChunk_okTranslation_with_terminal aligned value scope gpr memory width
      quantity ?_ ordered entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
  · exact .inr
      (memSingleSet_fault_taken_with_terminal terminal s va n acc aligned false value width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_with_terminal scope (.inl gpr) aligned faults (entry s rfl)))

theorem orderedReadChunk_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
      ∃ t, AArch64_MemSingle_read__1 va n acc aligned false s = .error
          (.User (.Error_ExceptionTaken ())) t ∧ terminal t :=
  atomicReadChunk_normal_or_fault_with_terminal scope data.data memory aligned quantity width
    (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) backed entry

theorem orderedStoreChunk_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) ∨
      ∃ t, AArch64_MemSingle_set__1 va n acc aligned false value s = .error
          (.User (.Error_ExceptionTaken ())) t ∧ terminal t :=
  atomicStoreChunk_normal_or_fault_with_terminal scope gpr memory aligned value quantity width
    (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) backed entry

theorem atomicRead_quantity_with_terminal {terminal : State → Prop} {s : State} {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va
                                    n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc false false) s (fun _ t => t.regs = s.regs) :=
      by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641) (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
      (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _ u
      second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result =>
      ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have ready := initial.trans checked
  rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, before,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ before
    (fun v t => v = true ∧ t = before)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf before = memOf s := by unfold memOf; rw [ready.2.1]
  have chunk := atomicReadChunk_normal_or_fault_with_terminal currentScope (.inl gpr)
      (orderedMemPremises scope memory ready.1)
    aligned quantity width ordered
    (by rw [sameMem]; intro alt member pa a g p outcome
        obtain ⟨ram, bound, bytes⟩ := backing alt member pa a g p outcome
        exact ⟨ram, bound, by unfold ReadBacked at bytes ⊢; simpa only [ready.2.1] using bytes⟩)
    (fun t same => entry t (same.trans ready.1))
  rcases chunk with ⟨v, done, result, post⟩ | ⟨t, fault, ended⟩
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
    have eq := same.trans ready.1
    have endian := orderedBigEndian_run scope gpr little eq
    dsimp only [aligned] at result
    refine Or.inl ⟨v, LdstKit.bigEndState done, ?_, (frame_bigEndState done).1.trans eq⟩
    simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, result, endian,
      Sail.BitVec.castWidth_eq, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · dsimp only [aligned] at fault
    exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, Bind.bind, EStateM.bind, fault], ended⟩

theorem atomicStore_quantity_with_terminal {terminal : State → Prop} {s : State} {va : BitVec 64}
    {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
        (quantity : inQuantity16 va n)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va
                                    n else pure false)
      t (fun b u => b = false ∧ Frame t u))
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) s
        (fun _ t => t.regs = s.regs) :=
      by
  let aligned := IsAligned__1 va n
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) FrameOk.undefConstraint) (fun _ _ f => f))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) FrameOk.undefBool) (fun _ _ f => f))) fun _ u second => ?_
  have initial := frame.trans second
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (guard u initial)) fun _ before result =>
      ?_
  obtain ⟨rfl, checked⟩ := result
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have prep := initial.trans checked
  have endian := orderedBigEndian_run scope gpr little prep.1
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨false, _, endian, rfl, rfl⟩ :
    Runs (BigEndian acc.acctype) before (fun v t => v = false ∧ t = LdstKit.bigEndState before)))
    fun _ t effect => ?_
  obtain ⟨rfl, fixed⟩ := effect
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let after := LdstKit.bigEndState before
  have ready := prep.trans (frame_bigEndState before)
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (⟨true, after,
    quantityGate_true ready.1 memory width quantity, rfl, rfl⟩ : Runs _ after
    (fun v t => v = true ∧ t = after)))
    fun _ t decision => ?_
  obtain ⟨rfl, fixed⟩ := decision
  subst t
  simp only [ite_true]
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.assert (s := after) (P := fun _ t => t = after) sizeOK rfl)) fun _ t same => ?_
  subst t
  simp only [Sail.BitVec.castWidth_eq]
  have currentScope := inScope_same_regs_mem scope ready.1 ready.2.1
  have sameMem : memOf after = memOf s := by unfold memOf; rw [ready.2.1]
  rcases atomicStoreChunk_normal_or_fault_with_terminal currentScope gpr
      (orderedMemPremises scope memory ready.1)
    aligned value quantity width ordered (by rw [sameMem]; exact backing)
    (fun t same => entry t (same.trans ready.1)) with ⟨out, done, result, post⟩ | fault
  · obtain ⟨_, _, _, _, _, _, _, same, _⟩ := post
    exact Or.inl ⟨out, done, result, same.trans ready.1⟩
  · exact Or.inr fault

private theorem orderedRead_cross_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (data : DataLoadAcc acc)
        (memory : MemPremises s)
    (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
     (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (backed : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ j < 1, isMMIO (pa + j) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            ReadBacked 1 pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc false false) s (fun _ t => t.regs = s.regs) :=
      by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  have raw := memRead2_byteCross_of_guard_with_terminal (terminal := terminal) scope data memory
      guard width false misaligned crosses noHalves
    (fun _ _ mem => CrossingReadMemory s c acc va n mem) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i inside flag t regs stable
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := orderedReadChunk_normal_or_fault_with_terminal here data prem flag quantity
        (.inl rfl) ordered
      (backed i inside flag t regs stable) (fun u eq => entry u (eq.trans regs))
    unfold AArch64_MemSingle_read
    rcases outcome with ⟨value, u, completed, post⟩ | ⟨u, fault, ended⟩
    · obtain ⟨same, readAddresses, present⟩ := readDataPost_scopeFrame data.data post
      refine .inl ⟨value, u, by simp only [Functor.map, EStateM.map, completed,
                                           Sail.BitVec.castWidth_eq],
        same.trans regs, ?_, fun address wasPresent => present address
          (stable.2 address wasPresent)⟩
      intro j limit
      exact (readAddresses _ _).trans (stable.1 j limit)
    · exact .inr ⟨u, by simp only [Functor.map, EStateM.map, fault], ended⟩
  rcases raw with ⟨v, t, completed, regs, _⟩ | fault
  · exact .inl ⟨v, t, completed, regs⟩
  · exact .inr fault

private theorem orderedStore_cross_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (value : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
        (crosses : ¬ inQuantity16 va n)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (guard : ∀ t, Frame s t → Runs (AArch64_UnalignedAccessFaults acc va n) t
     (fun b u => b = false ∧ Frame t u))
    (lanes : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (ram : ∀ i < n, ∀ aligned t, t.regs = s.regs → CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) s
        (fun _ t => t.regs = s.regs) :=
      by
  have aligned : isAligned va n = false := by
    cases check : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned (.inr width) check))
  have misaligned := isAligned1_false va n (.inr width) aligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
      rw [gpr]; rfl
  have endian : BigEndian acc.acctype = BigEndian .AccessType_GPR := by rw [gpr]
  have raw := memSet2_byteCross_of_guard_with_terminal (terminal := terminal) scope endian memory
      guard noHalves value width false misaligned crosses little
    (CrossingReadMemory s c acc va n) ⟨fun _ _ => rfl, fun _ => id⟩ ?_
  case refine_1 =>
    intro i inside flag byte t regs stable
    obtain ⟨here, prem⟩ := orderedRoomAtLane scope lanes memory stable regs inside
    have quantity : inQuantity16 (va + BitVec.ofNat 64 i) 1 :=
      inQuantity16_of_aligned (.inl rfl) (by rw [isAligned, Nat.mod_one]; rfl)
    have outcome := orderedStoreChunk_normal_or_fault_with_terminal here gpr prem flag byte quantity
        (.inl rfl) ordered
      (by intro alt member pa a g p result
          obtain ⟨ordinary, bound, _⟩ := ram i inside flag t regs stable alt member pa a g p result
          refine ⟨fun j hj => ?_, bound⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary)
      (fun u same => entry u (same.trans regs))
    unfold AArch64_MemSingle_set
    rcases outcome with ⟨_, u, completed, post⟩ | ⟨u, fault, ended⟩
    · have future j (hj : j < n) := storeDataPost_scopeFrame (.inl gpr) flag
        (Sail.BitVec.castWidth byte) post (va + BitVec.ofNat 64 j) (accessOf acc true) (by
          intro alt member pa a g p result desc found k within b offset
          simpa only [show k = 0 by omega, Nat.add_zero] using
            (ram i inside flag t regs stable alt member pa a g p result).2.2 j hj desc
              (by rw [← stable.1 j hj]; exact found) b offset)
      have effect := future i inside
      exact .inl ⟨_, u, completed, effect.1.trans regs,
        fun j hj => (future j hj).2.1.trans (stable.1 j hj),
        fun address present => effect.2.2 address (stable.2 address present)⟩
    · exact .inr ⟨u, fault, ended⟩
  rcases raw with ⟨v, t, completed, regs, _⟩ | fault
  · exact .inl ⟨v, t, completed, regs⟩
  · exact .inr fault

public theorem orderedMemRead_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (ready : PlainGprReadReady s va n acc c) (gpr : acc.acctype = .AccessType_GPR)
    (data : DataLoadAcc acc) (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    (∃ value t, Mem_read va n acc s = .ok value t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  obtain ⟨scope, lanes, memory, little, whole, bytes, _⟩ := ready
  have gate t (frame : Frame s t) := orderedAlignment_run (n := n) c scope frame memory gpr
    data.plain.1 data.plain.2.1 data.plain.2.2 ordered
        (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  cases fault : orderedAlignmentFault s va n
  · have good t (frame : Frame s t) := by simpa only [fault] using gate t frame
    have raw : NormalOrTakenWith terminal (Mem_read__2 va n acc false false) s
        (fun _ t => t.regs = s.regs) :=
      by
      by_cases qty : inQuantity16 va n
      · exact atomicRead_quantity_with_terminal scope gpr memory width qty
          (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) little good (whole qty) entry
      · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width qty
        refine orderedRead_cross_with_terminal scope gpr data memory nonByte qty ordered ?_
            (lanes qty) ?_ entry
        · intro t frame
          simpa only [misaligned, Bool.not_false, ite_true] using good t frame
        · intro i inside aligned t regs stable alt member pa a g p result
          obtain ⟨ordinary, bound, present⟩ :=
            bytes qty i inside aligned t regs stable alt member pa a g p result
          refine ⟨fun j hj => ?_, bound, present⟩
          simpa only [show j = 0 by omega, Nat.add_zero] using ordinary
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    rcases raw with ⟨v, t, read, regs⟩ | ⟨t, failed, ended⟩
    · exact .inl ⟨v, t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, read, Sail.BitVec.castWidth_eq], regs⟩
    · exact .inr ⟨t, by simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, failed], ended⟩
  · apply Or.inr
    exact memRead_alignmentFault_taken_with_terminal width
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false, fault] using gate t frame)
      scope.plain.2.2.2.1 entry

public theorem orderedMemStore_normal_or_fault_with_terminal {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR)
    (exclusive : acc.exclusive = false) (atomic : acc.atomicop = false) (noRcw : acc.rcw = false)
    (memory : MemPremises s) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (lanes : ¬ inQuantity16 va n → ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (whole : inQuantity16 va n → ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n))
                                          va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p → (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (bytes : ¬ inQuantity16 va n → ∀ i < n, ∀ aligned t, t.regs = s.regs →
      CrossingReadMemory s c acc va n t.mem →
      ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → isMMIO pa = false ∧ pa + 1 ≤ 2 ^ 56 ∧
          ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
            ∀ k < 8, pa ≠ a + k)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ t, Mem_set va n acc value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  have gate t (frame : Frame s t) :=
    orderedAlignment_run (n := n) c scope frame memory gpr exclusive atomic noRcw ordered
    (by rcases width with rfl | rfl | rfl | rfl | rfl <;> decide)
  cases fault : orderedAlignmentFault s va n
  · have good t (frame : Frame s t) := by simpa only [fault] using gate t frame
    have raw : NormalOrTakenWith terminal (Mem_set__2 va n acc false false value) s
        (fun _ t => t.regs = s.regs) :=
      by
      by_cases qty : inQuantity16 va n
      · exact atomicStore_quantity_with_terminal scope gpr memory value width qty
          (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) little good (whole qty) entry
      · obtain ⟨nonByte, misaligned⟩ := orderedCross_width width qty
        refine orderedStore_cross_with_terminal scope gpr memory value nonByte qty ordered little ?_
            (lanes qty) (bytes qty) entry
        intro t frame
        simpa only [misaligned, Bool.not_false, ite_true] using good t frame
    rcases raw with ⟨out, t, written, regs⟩ | failed
    · cases out
      exact .inl ⟨t, written, regs⟩
    · exact .inr failed
  · exact .inr (memSet2_alignmentFault_taken_with_terminal false false value
      (fun t frame => by simpa only [Bool.false_eq_true, ite_false,
                                     fault] using gate t frame) scope.plain.2.2.2.1 entry)

end IsaWitness.Std.Translate.Proof
end
