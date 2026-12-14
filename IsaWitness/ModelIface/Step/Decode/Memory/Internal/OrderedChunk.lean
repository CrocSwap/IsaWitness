/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryAlignmentFault
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadCross
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Step.Kit.ArchAliases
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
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
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

private theorem orderedAtomicChoice (va : BitVec 64) (ad : AddressDescriptor)
    (acc : AccessDescriptor)
    (aligned pair seed : Bool) (s : State)
        (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (transferAtomic va ad acc aligned pair seed) s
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
      refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk chooses (fun _ _ f => f))) fun
          permit cut frame => ?_
      cases permit
      · simp only [Bool.not_false, ite_true, pure_bind]
        obtain ⟨final, taken⟩ := alignmentAbort_taken acc va noLs64 (entry cut frame.1)
        exact .inr
            ⟨final, by
                rw [← bind_assoc]; exact IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken⟩
      · exact Or.inl ⟨true, cut, rfl, rfl, frame⟩
    · exact Or.inl ⟨true, s, rfl, rfl, Frame.refl s⟩

/-- A successfully translated ordered chunk takes either an actual RAM read or
the permitted misaligned atomic DataAbort. -/
private theorem readOrderedChunk_okTranslation {s : State} {va : BitVec 64}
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
    (abort : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) := by
  unfold AArch64_MemSingle_read__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) (fun label => FrameOk.map _ (FrameOk.undefBvAt label _)))
    (fun _ _ f => f))) fun initial v entry => ?_
  have J := inScope_same_regs_mem I entry.1 entry.2.1
  have hmem : memOf v = memOf s := by unfold memOf; rw [entry.2.1]
  have lse : HaveLSE2Ext () v = .ok true v := by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.lse2]
  refine normalOrTaken_bind (normalOrTaken_of_run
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
  have mte : HaveMTE2Ext () v = .ok false v := by
      unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, entry.1, M.noMTE2]
  -- The three prefixes read the quantity, MTE enable, and translation in sequence.
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.bind ⟨true, v, allIn,
                Runs.assert rfl rfl⟩ : Runs _ v (fun _ t => t = v))) fun _ t same => ?_
  subst t
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.bind ⟨false, v, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) v
          (fun b t => b = false ∧ t = v)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTaken_bind (normalOrTaken_of_run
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
  refine normalOrTaken_bind
      (normalOrTaken_of_run (⟨_, _, tme,
                              rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t same =>
                              ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated =
      .ok false translated := by
    rw [bind_okS (show HaveMTE2Ext () translated = .ok false translated by
        rw [HaveMTE2Ext, feature_run, noTags])]
    rfl
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨_, _, query, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  have spe : readReg Register.SPESampleInFlight translated = .ok false translated :=
    congrArg (fun b => EStateM.Result.ok b translated) quiet
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨_, _, spe, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed before atomicDraw
    => ?_
  have regs := atomicDraw.1.trans walkS.1
  refine normalOrTaken_bind
      (orderedAtomicChoice va ad acc aligned false seed before ordered I.plain.2.2.2.1
    (fun t same => abort t (same.trans regs))) fun atomic chosen permit => ?_
  obtain ⟨rfl, atomicFrame⟩ := permit
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun initStatus ready
    statusDraw => ?_
  have whole := walkS.then_frame ((atomicDraw.trans atomicFrame).trans statusDraw)
  have actualRegular : ∀ i < n, isMMIO (ad.paddress.address.toNat + i) = false := by
      rw [actualPA]; exact regular
  have actualPresent : ∀ i < n, ∃ b, ready.mem.get? (ad.paddress.address.toNat + i) = some b := by
    rw [whole.2.1, actualPA]
    exact fun i hi => Option.isSome_iff_exists.mp (present i hi)
  have bound : 0 < n := by omega
  have noPair : (false : Bool) = true → n = 8 ∨ n = 16 := fun h => False.elim (Bool.false_ne_true h)
  have transfer := transferRead_run (s := ready) (ad := ad) (acc := acc) aligned false true
      initStatus initial
    bound noPair (actualPA ▸ noWrap) actualRegular actualPresent
  change NormalOrTaken (readSinglePhysical ad n acc aligned false true initStatus initial) ready _
  rw [transferRead_eq _ _ _ _ _ _ _ _ bound noPair]
  refine normalOrTaken_of_run (transfer.mono fun result final ⟨frame, bytes⟩ => ?_)
  refine ⟨alt, member, pa, attrs, ng, gp, success, frame.regs.trans whole.1,
          frame.mem.trans whole.2.1,
    ?_, frame.choice.trans whole.2.2.2.1, frame.cycles.trans whole.2.2.2.2.1,
    frame.output.trans whole.2.2.2.2.2.1, frame.tags.trans whole.2.2.2.2.2.2⟩
  simpa only [whole.2.1, actualPA] using bytes


/-- A successfully translated ordered store chunk chooses the real atomic write
or takes the model's misaligned atomic DataAbort. -/
private theorem storeOrderedChunk_okTranslation {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat} (aligned : Bool) (value : BitVec (n * 8))
    (I : InScope s va acc c) (gpr : acc.acctype = .AccessType_GPR) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (allGood : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧ (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (abort : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    NormalOrTaken (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) :=
        by
  unfold AArch64_MemSingle_set__1
  have sizeOk : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.assert (s := s) (P := fun _ t => t = s) sizeOk rfl)) fun _ t same => ?_
  subst t
  have lse : HaveLSE2Ext () s = .ok true s := by
      unfold HaveLSE2Ext; rw [Exception.isFeatureImplemented_run, M.lse2]
  refine normalOrTaken_bind (normalOrTaken_of_run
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
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.bind ⟨true, s, allIn,
                Runs.assert rfl rfl⟩ : Runs _ s (fun _ t => t = s))) fun _ t same => ?_
  subst t
  have mte : HaveMTE2Ext () s = .ok false s := by
      unfold HaveMTE2Ext; rw [Exception.isFeatureImplemented_run, M.noMTE2]
  refine normalOrTaken_bind (normalOrTaken_of_run
    (Runs.bind ⟨false, s, mte, Runs.pure ⟨rfl, rfl⟩⟩ :
      Runs (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked)) s
          (fun b t => b = false ∧ t = s)))
    fun _ t same => ?_
  obtain ⟨rfl, fixed⟩ := same
  subst t
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  refine normalOrTaken_bind (normalOrTaken_of_run (translateAddress I (.inl gpr) aligned _))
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
  refine normalOrTaken_bind
      (normalOrTaken_of_run (⟨_, _, tme,
                              rfl⟩ : Runs _ translated (fun _ u => u = translated))) fun _ t same =>
                              ?_
  subst t
  simp only [I.plain.1, Bool.false_eq_true, ite_false, pure_bind, ite_self]
  have query : (do let on ← HaveMTE2Ext (); pure (on && acc.tagchecked) : SailM Bool) translated =
      .ok false translated := by
    rw [bind_okS (show HaveMTE2Ext () translated = .ok false translated by
        rw [HaveMTE2Ext, feature_run, noTags])]
    rfl
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨_, _, query, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  have spe : readReg Register.SPESampleInFlight translated = .ok false translated :=
    congrArg (fun b => EStateM.Result.ok b translated) quiet
  refine normalOrTaken_bind (normalOrTaken_of_run (⟨_, _, spe, rfl, rfl⟩ :
    Runs _ translated (fun b u => b = false ∧ u = translated))) fun _ t result => ?_
  obtain ⟨rfl, fixed⟩ := result
  subst t
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefPMRS) (fun _ _ f => f))) fun _ before statusDraw =>
    ?_
  refine normalOrTaken_bind (normalOrTaken_of_run (Runs.frameOk
    (FrameOk.bind (FrameOk.occ _) FrameOk.undefBool) (fun _ _ f => f))) fun seed stage atomicDraw =>
    ?_
  have regs := atomicDraw.1.trans (statusDraw.1.trans walked.1)
  refine normalOrTaken_bind
      (orderedAtomicChoice va ad acc aligned false seed stage ordered I.plain.2.2.2.1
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
  refine normalOrTaken_bind (normalOrTaken_of_run (physMemWrite_run ad n acc _ chosen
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


theorem atomicReadChunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
        (data : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
      ∃ t, AArch64_MemSingle_read__1 va n acc aligned false s = .error
          (.User (.Error_ExceptionTaken ())) t :=
        by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine readOrderedChunk_okTranslation aligned scope data memory width quantity ?_ ordered entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    obtain ⟨ram, bound, bytes⟩ := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa
        attrs ng gp outcome
    exact ⟨pa, attrs, ng, gp, outcome, ram, bound,
           fun i hi => Option.isSome_iff_exists.mpr (bytes i hi)⟩
  · exact .inr
      (memSingleRead_fault_taken s va n acc aligned false width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken scope data aligned faults (entry s rfl)))

theorem atomicStoreChunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) ∨
      ∃ t, AArch64_MemSingle_set__1 va n acc aligned false value s = .error
          (.User (.Error_ExceptionTaken ())) t :=
        by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · refine storeOrderedChunk_okTranslation aligned value scope gpr memory width quantity ?_ ordered
      entry
    intro selected member
    rw [singleton, List.mem_singleton] at member
    subst selected
    exact ⟨pa, attrs, ng, gp, outcome,
      backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
  · exact .inr
      (memSingleSet_fault_taken s va n acc aligned false value width quantity memory.lse2
          memory.noMTE2
      (translateData_fault_taken scope (.inl gpr) aligned faults (entry s rfl)))

theorem orderedReadChunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (aligned : Bool) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    Runs (AArch64_MemSingle_read__1 va n acc aligned false) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
      ∃ t, AArch64_MemSingle_read__1 va n acc aligned false s = .error
          (.User (.Error_ExceptionTaken ())) t :=
  atomicReadChunk_normal_or_fault scope data.data memory aligned quantity width
    (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) backed entry

theorem orderedStoreChunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (aligned : Bool) (value : BitVec (n * 8)) (quantity : inQuantity16 va n)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    Runs (AArch64_MemSingle_set__1 va n acc aligned false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n
       (Sail.BitVec.castWidth value) t) ∨
      ∃ t, AArch64_MemSingle_set__1 va n acc aligned false value s = .error
          (.User (.Error_ExceptionTaken ())) t :=
  atomicStoreChunk_normal_or_fault scope gpr memory aligned value quantity width
    (by cases acc.exclusive <;> cases acc.atomicop <;> simp_all) backed entry

end IsaWitness.Std.Translate.Proof

end
