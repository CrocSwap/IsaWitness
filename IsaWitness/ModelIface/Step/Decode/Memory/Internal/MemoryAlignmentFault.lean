/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData
public import IsaWitness.ModelIface.Step.Kit.FrameTac2
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Regime
    IsaWitness.Std.LdstKit

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- The hardware quantity test used by the LSE2 alignment paths. -/
def inQuantity16Flag (va : BitVec 64) (n : Nat) : Bool :=
  Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16

theorem inQuantity16Flag_iff (va : BitVec 64) (n : Nat) :
    inQuantity16Flag va n = true ↔ inQuantity16 va n := Iff.rfl

private theorem quantity16_run (va : BitVec 64) (n : Nat) (bound : n ≤ 16) (s : State) :
    AllInAlignedQuantity va n 16 s = .ok (inQuantity16Flag va n) s := by
  unfold AllInAlignedQuantity
  have checked : ((n : Int) ≤b 16) = true := by simp; omega
  rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ s = .ok () s by rw [checked]; rfl)]
  rfl

/-- Ordered accesses consult SCTLR.nAA after the LSE2 check.
Exclusive and atomic accesses use the same quantity test without the SCTLR read. -/
theorem unalignedLse2_run {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : noAArch32Above s.regs)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (memory : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR) (noRcw : acc.rcw = false) (noLs64 : acc.ls64 = false)
    (bound : n ≤ 16) :
    Runs (AArch64_UnalignedAccessFaults acc va n) s
      (fun b t => b = (if acc.exclusive || acc.atomicop then !inQuantity16Flag va n
        else if (acc.acqsc || acc.acqpc || acc.relsc) && (_get_SCTLRType_nAA (sctlr0 s.regs) == 0#1)
        then !inQuantity16Flag va n else false) ∧ Frame s t) := by
  unfold AArch64_UnalignedAccessFaults
  refine Runs.bind
      (runs_of_runVal (alignmentEnforced_det s el0) memory.noAlignCheck rfl fun t frame => ?_)
  have notGcs : (acc.acctype == .AccessType_GCS) = false := by rw [gpr]; rfl
  simp only [Bool.false_eq_true, ite_false, notGcs, noRcw, noLs64]
  have lse : HaveLSE2Ext () t = .ok true t := by
    rw [HaveLSE2Ext, feature_run, frame.1, memory.lse2]
  cases exclusiveOrAtomic : acc.exclusive || acc.atomicop
  · simp only [Bool.false_eq_true, ite_false]
    cases ordered : (acc.acqsc || acc.acqpc || acc.relsc)
    · exact Runs.pure ⟨rfl, frame⟩
    · simp only [ite_true]
      refine Runs.bind ⟨true, t, lse, ?_⟩
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      let after := bumpState 667 (skipState (regime0Sites t.regs) t)
      have query := sctlr1_run t (frame.1.symm ▸ el0) (frame.1.symm ▸ no32) (frame.1.symm ▸ aa64)
      have afterFrame : Frame s after :=
        frame.trans ((frame_skip _ _).trans (IsaWitness.Std.Mem.Store.frame_bump _ _))
      refine Runs.bind ⟨sctlr0 t.regs, after, query, ?_⟩
      simp only [frame.1]
      cases check : _get_SCTLRType_nAA (sctlr0 s.regs) == 0#1
      · exact Runs.pure ⟨rfl, afterFrame⟩
      · exact Runs.bind ⟨inQuantity16Flag va n, after, quantity16_run va n bound after,
                         Runs.pure ⟨rfl, afterFrame⟩⟩
  · simp only [ite_true]
    refine Runs.bind ⟨true, t, lse, ?_⟩
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    exact Runs.bind ⟨inQuantity16Flag va n, t, quantity16_run va n bound t, Runs.pure ⟨rfl, frame⟩⟩

private theorem alignmentGpc_record (s : State) :
    Runs (GPCNoFault ()) s (fun record t => record.gpf = .GPCF_None ∧ Frame s t) := by
  unfold GPCNoFault
  have draw (label : ChoiceLabel) : FrameOk (undefined_GPCFRecord label ()) := by
    unfold undefined_GPCFRecord
    step_frame_tac2
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ 883) draw) fun _ t frame => ?_)
  exact Runs.pure ⟨rfl, frame⟩

/-- The exact model alignment record has the data-abort input fields. -/
theorem alignmentFault_record (acc : AccessDescriptor) (s : State) (noLs64 : acc.ls64 = false) :
    Runs (AlignmentFault acc) s (fun fault t =>
      Exception.TranslationFaultShape fault ∧ fault.access = acc ∧ Frame s t) := by
  unfold AlignmentFault
  refine Runs.bind
      (Runs.frameOk (FrameOk.bind (FrameOk.occ 1251) FrameOk.undefFR) fun _ t outer => ?_)
  dsimp only
  refine Runs.bind ((alignmentGpc_record t).mono fun gpc u effect => ?_)
  exact Runs.pure
      ⟨⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by change (0 : Int) ≤ 0; decide, by
          change (0 : Int) ≤ 3; decide, rfl, effect.1, noLs64⟩,
    rfl, outer.trans effect.2⟩

theorem alignmentAbort_taken {s : State} (acc : AccessDescriptor) (va : BitVec 64)
    (noLs64 : acc.ls64 = false)
    (entry : DataAbortEntry s acc) :
    ∃ final, (AlignmentFault acc >>= AArch64_Abort va) s = .error (.User (.Error_ExceptionTaken ()))
        final :=
      by
  obtain ⟨fault, before, record, shape, access, frame⟩ := alignmentFault_record acc s noLs64
  obtain ⟨final, taken⟩ := entry va fault before shape access frame.1
  exact ⟨final, (bind_okS record).trans taken⟩


def alignmentAbortGuard (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (pair : Bool) : Prop :=
  ∀ t, Frame s t →
    Runs (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
      then AArch64_UnalignedAccessFaults acc va n else pure false)
      t (fun flag u => flag = true ∧ Frame t u)

private theorem memRead2_alignmentFault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} (pair highFirst : Bool)
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    ∃ final, Mem_read__2 va n acc pair highFirst s = .error (.User (.Error_ExceptionTaken ())) final
        :=
      by
  let Taken (result : EStateM.Result (Sail.Error exception) State (BitVec (n * 8))) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change Taken (Mem_read__2 va n acc pair highFirst s)
  unfold Mem_read__2
  dsimp only
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8)))))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine StepFetch.result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  obtain ⟨final, taken⟩ := alignmentAbort_taken acc va noLs64 (entry cut (ready.trans cutFrame).1)
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken⟩

/-- An alignment fault observed at the actual load guard takes the real DataAbort. -/
theorem memRead_alignmentFault_taken {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (guard : alignmentAbortGuard s va n acc false)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    ∃ final, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨t, taken⟩ := memRead2_alignmentFault_taken false false guard noLs64 entry
  exact ⟨t, by simp only [Mem_read, sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
    Functor.map, EStateM.map, taken]⟩

/-- An alignment fault observed at the actual store guard takes the real DataAbort. -/
theorem memSet2_alignmentFault_taken {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (pair highFirst : Bool) (value : BitVec (n * 8))
    (guard : alignmentAbortGuard s va n acc pair)
    (noLs64 : acc.ls64 = false) (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    ∃ final, Mem_set__2 va n acc pair highFirst value s = .error (.User (.Error_ExceptionTaken ()))
        final :=
      by
  let Taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change Taken (Mem_set__2 va n acc pair highFirst value s)
  unfold Mem_set__2
  dsimp only
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
    (fun _ _ f => f)) fun _ t first => ?_
  refine StepFetch.result_after_ok (P := Taken) (Runs.frameOk
    (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
    (fun _ _ f => f)) fun _ u second => ?_
  have ready :=  first.trans second
  refine StepFetch.result_after_ok (P := Taken) (guard u ready) fun _ cut ran => ?_
  obtain ⟨rfl, cutFrame⟩ := ran
  simp only [ite_true]
  obtain ⟨final, taken⟩ := alignmentAbort_taken acc va noLs64 (entry cut (ready.trans cutFrame).1)
  exact ⟨final, IsaWitness.Std.Kit.StepRuntime.bind_error _ _ _ _ _ taken⟩

end IsaWitness.Std.Translate.Proof

end
