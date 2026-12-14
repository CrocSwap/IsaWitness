/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusivePayload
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.Ordered.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.Memory.Defs.MemStep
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.RangedBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.ReadyBtiStep.Defs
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
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortTarget
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Walk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Walk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Walk
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Primitives
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.UserOnly.Contracts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.TranslateFault
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadChunk
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.LoadSingleRaw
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
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.LoadRead2
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)

namespace IsaWitness.Std.Translate.Proof

set_option autoImplicit false

/-- At a physical read chunk whose translation faults, the model returns the
architectural result of the abort before reaching any payload read. -/
theorem memSingleRead_fault_taken (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (aligned pair : Bool) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, AArch64_MemSingle_read__1 va n acc aligned pair s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (AArch64_MemSingle_read__1 va n acc aligned pair s)
  unfold AArch64_MemSingle_read__1
  have sizeOk : ArmFull.assert ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1631)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  have lseOn : HaveLSE2Ext () t = .ok true t := by
    rw [HaveLSE2Ext, feature_run, frame.1, lse]
  rw [bind_okS lseOn]
  simp only [ite_true]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 t = .ok true t := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ t = .ok () t by
      rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result t) quantity
  refine StepFetch.result_after_ok (P := taken)
    (Runs.bind ⟨true, t, inQuantity, Runs.assert rfl rfl⟩ :
      Runs (do
        let valid ← AllInAlignedQuantity va n 16
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:27991.54-27991.55") t
        (fun _ u => u = t)) fun _ u stateEq => ?_
  subst u
  have tagQuery : (do
      let enabled ← HaveMTE2Ext ()
      pure (enabled && acc.tagchecked) : SailM Bool) t = .ok false t := by
    have off : HaveMTE2Ext () t = .ok false t := by
      rw [HaveMTE2Ext, feature_run, frame.1, mte]
    rw [bind_okS off]
    simp only [Bool.false_and]
    rfl
  refine StepFetch.result_after_ok (P := taken)
    (⟨false, t, tagQuery, rfl, rfl⟩ :
      Runs (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked)) t
        (fun value u => value = false ∧ u = t)) fun value u post => ?_
  obtain ⟨rfl, stateEq⟩ := post
  subst u
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  obtain ⟨ad, u, completed, fault, abort⟩ := translateFault t frame
  refine StepFetch.result_after_ok (P := taken)
    (⟨ad, u, completed, fault, abort⟩ : Runs (AArch64_TranslateAddress va acc aligned n) t
      (fun result state => IsFault result = true ∧
        ∃ final, AArch64_Abort va result.fault state = .error (.User (.Error_ExceptionTaken ()))
            final)) ?_
  intro result state post
  obtain ⟨faulty, final, stops⟩ := post
  simp only [faulty, ite_true]
  exact ⟨final, by simp only [bind, EStateM.bind, stops]⟩

def ReadAlignmentGuard (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∀ t, Frame s t →
    Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun b u => b = false ∧ Frame t u)

private theorem readAlignmentGuard_of_aligned {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
        (aligned : IsAligned__1 va n = true) : ReadAlignmentGuard s va n acc := by
  intro t _
  simpa only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] using
    (Runs.pure ⟨rfl, Frame.refl t⟩ : Runs (pure false) t (fun b u => b = false ∧ Frame t u))

theorem readAlignmentGuard_of_unordered {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (data : DataLoadAcc acc) (memory : MemPremises s)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false) : ReadAlignmentGuard s va n acc :=
      by
  by_cases aligned : IsAligned__1 va n = true
  · exact readAlignmentGuard_of_aligned aligned
  · have misaligned : IsAligned__1 va n = false := by simpa only [Bool.not_eq_true] using aligned
    intro t frame
    simpa only [misaligned, Bool.not_false, ite_true] using
      (unalignedDataLoadFaults_run scope data memory frame.1 unordered :
        Runs (AArch64_UnalignedAccessFaults acc va n) t (fun b u => b = false ∧ Frame t u))

/-- A data translation fault in one quantity aborts before the paired or single load can read
    memory. -/
theorem memRead2_data_quantity_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (pair : Bool)
    (alignmentGuard : ∀ t, Frame s t →
      Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
        then AArch64_UnalignedAccessFaults acc va n else pure false) t
        (fun b u => b = false ∧ Frame t u))
    (quantity : inQuantity16 va n)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc
          (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st =
              .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final :=
      by
  let aligned := IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
  let taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (Mem_read__2 va n acc pair false s)
  unfold Mem_read__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
      (fun _ _ frame => frame)) fun _ u second => ?_
  have initialized := frame.trans second
  refine StepFetch.result_after_ok (P := taken) (alignmentGuard u initialized)
    fun guard atRead post => ?_
  obtain ⟨rfl, guarded⟩ := post
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have total := initialized.trans guarded
  have lseOn : HaveLSE2Ext () atRead = .ok true atRead := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 atRead = .ok true atRead := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atRead = .ok () atRead by
      rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result atRead) quantity
  have query : (do
      if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) atRead =
      .ok true atRead := by
    rw [bind_okS lseOn]
    simpa only [ite_true] using inQuantity
  rw [bind_assoc]
  refine StepFetch.result_after_ok (P := taken)
    (⟨true, atRead, query, rfl, rfl⟩ :
      Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false) atRead
        (fun enabled state => enabled = true ∧ state = atRead)) fun enabled state post => ?_
  obtain ⟨rfl, stateEq⟩ := post
  subst state
  simp only [ite_true]
  obtain ⟨final, abort⟩ := memSingleRead_fault_taken atRead va n acc aligned pair width quantity
    (by rw [total.1]; exact memory.lse2) (by rw [total.1]; exact memory.noMTE2)
    (fun cut last => translateFault cut (total.trans last))
  dsimp only [aligned] at abort
  exact ⟨final, by simp only [Functor.map, EStateM.map, bind, EStateM.bind, abort]⟩

theorem memRead2_quantity_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (gpr : acc.acctype = .AccessType_GPR)
    (pair : Bool)
    (alignmentGuard : ∀ t, Frame s t →
      Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
        then AArch64_UnalignedAccessFaults acc va n else pure false) t
        (fun b u => b = false ∧ Frame t u))
    (quantity : inQuantity16 va n)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc
          (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st =
              .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_read__2 va n acc pair false s = .error (.User (.Error_ExceptionTaken ())) final :=
  memRead2_data_quantity_fault_taken memory width (by rw [gpr]; rfl)
    pair alignmentGuard quantity translateFault

private theorem memRead_quantity_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (alignmentGuard : ReadAlignmentGuard s va n acc)
    (quantity : inQuantity16 va n)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc (IsAligned__1 va n) n st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨final, abort⟩ := memRead2_data_quantity_fault_taken memory width noHalves false
    alignmentGuard quantity translateFault
  refine ⟨final, ?_⟩
  unfold Mem_read
  have sizeOk : ArmFull.assert (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
    "sail-inputs/03-v8_base.sail:28178.48-28178.49" s = .ok () s := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  simp only [Functor.map, EStateM.map, abort]

/-- The actual abort after a data translation fault reaches architectural exception entry. -/
def DataAbortEntry (s : State) (acc : AccessDescriptor) : Prop :=
  ∀ (va : BitVec 64) (fault : FaultRecord) (before : State),
    Exception.TranslationFaultShape fault → fault.access = acc → before.regs = s.regs →
    ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final

def DataReadAbortEntry (s : State) (acc : AccessDescriptor) : Prop := DataAbortEntry s acc

/-- Run the model translation up to its actual data abort, including its leaf effects. -/
theorem translateData_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataAbortEntry s acc) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final := by
  intro cut frame
  have scopeCut := inScope_same_regs_mem scope frame.1 frame.2.1
  obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
    Exception.translateAddress_with_fault_shape scopeCut aligned n
  have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  obtain ⟨kind, level, outcome⟩ := faults alt (by simpa only [bytes] using member)
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have fault : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl
  obtain ⟨shape, access⟩ := abi fault
  have leafRegs : (leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut).regs =
      cut.regs :=
    by
    unfold leafBase
    split
    · rw [regsAt_data (by rcases dataKind with kind | kind <;> rw [kind] <;> rfl)]
    · rfl
  have abortRegs := walked.1.trans (leafRegs.trans frame.1)
  obtain ⟨final, taken⟩ := entry va ad.fault beforeAbort shape access abortRegs
  exact ⟨ad, beforeAbort, translated, fault, final, taken⟩

theorem translateGpr_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR) (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataAbortEntry s acc) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final :=
  translateData_fault_taken scope (.inl gpr) aligned faults entry

private theorem memRead_quantity_translationFault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (alignmentGuard : ReadAlignmentGuard s va n acc)
    (quantity : inQuantity16 va n)
    (memory : MemPremises s)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataReadAbortEntry s acc) :
    ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  exact memRead_quantity_fault_taken memory width noHalves alignmentGuard quantity
    (translateData_fault_taken scope dataKind (IsAligned__1 va n) faults entry)

/-- For data, choices in a fault's leaf writeback cannot turn it into a success. -/
theorem dataTranslation_cases (c : Cfg) (mem : PhysMem) (acc : Access) (va : BitVec 64)
    (data : acc.fetch = false) :
    (∃ alt pa attrs ng gp, (translate c mem acc va).alts = [alt] ∧
      alt.outcome = .ok pa attrs ng gp) ∨
    (∀ alt ∈ (translate c mem acc va).alts, ∃ kind level, alt.outcome = .fault kind level) := by
  obtain noLeaf | ⟨fresh, reads, kind, level, failed⟩ | ⟨fresh, reads, level, ptr, desc, perms,
                                                         leaf⟩ :=
    translate_cases c mem acc va
  · right
    rw [translate_noleaf c mem acc va noLeaf]
    intro alt member
    rw [List.mem_singleton] at member
    subst alt
    exact ⟨_, _, rfl⟩
  · right
    rw [translate_walkErr c mem acc va fresh failed]
    intro alt member
    rw [List.mem_singleton] at member
    subst alt
    exact ⟨kind, level, rfl⟩
  · obtain ⟨badAlign, badPerm, device, af, db, _, _, dev, _, _, shape⟩ :=
      translate_ok_shape c mem acc va fresh leaf
    have noIFetch : device = false := by simp [dev, data]
    have faultAlts (kind : FaultKind) : ∀ alt ∈ fAlts level ptr desc af db kind,
        ∃ reason atLevel, alt.outcome = .fault reason atLevel := by
      intro alt member
      unfold fAlts at member
      obtain ⟨flag, _, inner⟩ := List.mem_flatMap.mp member
      obtain ⟨writeback, _, rfl⟩ := List.mem_map.mp inner
      exact ⟨kind, level, rfl⟩
    rw [shape]
    by_cases alignment : badAlign = true
    · simpa only [alignment, ite_true] using
        (Or.inr (faultAlts .alignment) :
          (∃ alt pa attrs ng gp, fAlts level ptr desc af db .alignment = [alt] ∧
            alt.outcome = .ok pa attrs ng gp) ∨ _)
    by_cases denied : badPerm = true
    · simp only [alignment, noIFetch, Bool.false_eq_true, ite_false, denied, ite_true]
      exact Or.inr (faultAlts .permission)
    · simp only [alignment, noIFetch, Bool.false_eq_true, ite_false, denied]
      exact Or.inl ⟨_, _, _, _, _, rfl, rfl⟩

/-- An aligned GPR load uses its backed physical read after successful translation
or propagates the architectural exception from its routed translation fault. -/
theorem memRead_aligned_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : isAligned va n = true) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
    (∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final) := by
  have data : (accessOf acc true).fetch = false := by
    unfold accessOf
    rw [gpr]
    rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc true) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧
          ∀ i < n, ∃ b, (applyUpdate c.ee s.mem selected.update).get? (pa + i) = some b := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      have covered := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp
          outcome
      exact ⟨pa, attrs, ng, gp, outcome, covered.1, covered.2⟩
    obtain ⟨value, final, completed, _⟩ :=
      alignedGprReadCall scope gpr memory width aligned (inQuantity16_of_aligned width aligned)
        little chunks
    exact Or.inl ⟨value, final, completed⟩
  · have modelAligned : IsAligned__1 va (n : Int) = true :=
      isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
    exact Or.inr (memRead_quantity_translationFault_taken scope (.inl gpr) (by rw [gpr]; rfl) width
      (readAlignmentGuard_of_aligned modelAligned) (inQuantity16_of_aligned width aligned) memory
      (by simpa only [modelAligned] using faults) entry)

/-- A plain GPR read inside one 16-byte quantity either reads backed bytes or takes its translation
    fault. -/
theorem memRead_quantity_data_normal_or_fault_regs {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    (∃ value final, Mem_read va n acc s = .ok value final ∧ final.regs = s.regs) ∨
    (∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final) := by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases dataAcc.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have readyChunks : ∀ selected ∈
      (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      have covered := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp
          outcome
      exact ⟨pa, attrs, ng, gp, outcome, covered.1, covered.2.1,
             fun i hi => Option.isSome_iff_exists.mpr (covered.2.2 i hi)⟩
    obtain ⟨value, final, completed, post⟩ :=
      memRead2_quantitySingle_run false scope dataAcc memory width quantity noHalves little
        (by intro ordered; rw [notOrdered] at ordered; cases ordered) readyChunks
    obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
    refine Or.inl ⟨value, final, ?_, regs⟩
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
      Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
  · exact Or.inr
      (memRead_quantity_translationFault_taken scope dataAcc.data noHalves width
          (readAlignmentGuard_of_unordered scope dataAcc memory notOrdered) quantity memory
      faults entry)

theorem memRead_quantity_data_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
    (∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final) := by
  rcases memRead_quantity_data_normal_or_fault_regs scope noHalves width dataAcc notOrdered quantity
      memory little backed entry with ⟨value, final, completed, _⟩ | fault
  · exact Or.inl ⟨value, final, completed⟩
  · exact Or.inr fault

theorem memRead_quantity_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc acc)
    (notOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (quantity : inQuantity16 va n) (memory : MemPremises s)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    (∃ value final, Mem_read va n acc s = .ok value final) ∨
    (∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final) :=
  memRead_quantity_data_normal_or_fault scope (by rw [gpr]; rfl) width dataAcc notOrdered
    quantity memory little backed entry

/-- On the actual translated data chunk, backed bytes give the load result and a translation fault
    takes the routed exception. -/
theorem memSingleRead_dataChunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (data : DataLoadAcc acc) (aligned : Bool) (quantity : inQuantity16 va n)
    (memory : MemPremises s)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    Runs (AArch64_MemSingle_read va n acc aligned) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
    (∃ final, AArch64_MemSingle_read va n acc aligned s =
      .error (.User (.Error_ExceptionTaken ())) final) := by
  have noFetch : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases data.data with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunk : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      have covers := backed alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp
          outcome
      exact ⟨pa, attrs, ng, gp, outcome, covers.1, covers.2.1,
             fun i hi => Option.isSome_iff_exists.mpr (covers.2.2 i hi)⟩
    refine Or.inl ?_
    unfold AArch64_MemSingle_read
    exact runs_map ((readSingleChunk_run aligned false scope data memory width
      (fun bad => False.elim (Bool.false_ne_true bad)) quantity chunk ordered).mono
      fun _ _ actual => ReadPost.cast actual)
  · obtain ⟨final, fault⟩ :=
    memSingleRead_fault_taken s va n acc aligned false width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken scope data.data aligned faults entry)
    exact Or.inr
        ⟨final, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault]⟩

theorem memSingleRead_chunk_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c)
    (_gpr : acc.acctype = .AccessType_GPR)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (data : DataLoadAcc acc) (aligned : Bool) (quantity : inQuantity16 va n)
    (memory : MemPremises s)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true)
    (backed : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
        ReadBacked n pa { s with mem := applyUpdate c.ee s.mem alt.update })
    (entry : DataReadAbortEntry s acc) :
    Runs (AArch64_MemSingle_read va n acc aligned) s
      (ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n) ∨
    (∃ final, AArch64_MemSingle_read va n acc aligned s =
      .error (.User (.Error_ExceptionTaken ())) final) :=
  memSingleRead_dataChunk_normal_or_fault scope width data aligned quantity memory ordered backed
      entry




end IsaWitness.Std.Translate.Proof
