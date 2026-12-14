/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Fetch.Internal.FetchData
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Internal.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreOrd
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePair
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StorePairU
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Regime IsaWitness.Std.Translate
namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- The actual single-chunk store takes a translation abort before touching the payload. -/
theorem memSingleSet_fault_taken (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    (aligned pair : Bool) (value : BitVec (n * 8)) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, AArch64_MemSingle_set__1 va n acc aligned pair value s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (AArch64_MemSingle_set__1 va n acc aligned pair value s)
  unfold AArch64_MemSingle_set__1
  have sizeOk : ArmFull.assert ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16)))))
      "sail-inputs/03-v8_base.sail:28082.69-28082.70" s = .ok () s := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  let t := s
  have frame := Frame.refl s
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
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:28085.54-28085.55") t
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
        (fun value u => value = false ∧ u = t)) fun tagEnabled u post => ?_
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


/-- The one-quantity store branch propagates the translation's actual architectural abort. -/
theorem memSet2_data_quantity_fault_taken {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (v : BitVec (n * 8)) (pair : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc
          (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st =
              .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) final :=
      by
  let taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (Mem_set__2 va n acc pair false v s)
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  refine StepFetch.result_after_ok (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw)) fun _ u draw => ?_
  have init := frame.trans draw
  have alignGuard : Runs
      (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) then
       AArch64_UnalignedAccessFaults acc va n else pure false)
      u (fun b before => b = false ∧ Frame u before) := by
    cases aligned : IsAligned__1 va
        (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
    · simpa only [aligned, Bool.not_false, ite_true] using
        (unalignedFaults_run scope store memory init.1 (n := (n : Int)))
    · simpa only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] using
        (Runs.pure ⟨rfl,
                    Frame.refl u⟩ : Runs (pure false) u (fun b before => b = false ∧ Frame u
                                                         before))
  refine StepFetch.result_after_ok (P := taken) alignGuard fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  rw [store.be, bind_okS (LdstKit.bigEndian_run before
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0))]
  have littleAt : LdstKit.bigEnd before.regs = false := by rw [checked.1]; exact hbe
  simp only [littleAt, Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 atStore = .ok true atStore := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by
        rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result atStore) quantity
  have query :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok true atStore := by
    rw [bind_okS lseOn]
    simpa only [ite_true] using inQuantity
  rw [bind_okS query]
  simp only [ite_true]
  have sizeOk : ArmFull.assert (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
      "sail-inputs/03-v8_base.sail:28292.52-28292.53" atStore = .ok () atStore := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS sizeOk]
  exact memSingleSet_fault_taken atStore va n acc
      (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) pair
    (Sail.BitVec.castWidth v) width quantity (by rw [total.1]; exact memory.lse2)
    (by rw [total.1]; exact memory.noMTE2) (fun cut last => translateFault cut (total.trans last))

theorem memSet2_quantity_fault_taken {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR) (v : BitVec (n * 8)) (pair : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc
          (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st =
              .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) final :=
  memSet2_data_quantity_fault_taken scope store memory (by rw [gpr]; rfl) v pair width
    quantity little translateFault

/-- A plain store within a 16-byte quantity performs its write or takes the actual translation
    fault. -/
theorem memSet2_quantity_data_normal_or_fault_regs {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntry s acc) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final ∧ final.regs = s.regs) ∨
    (∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ()))
     final) :=
      by
  have data : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rcases store.gpr with kind | kind <;> rw [kind] <;> rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc (IsAligned__1 va n)) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by
          rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va n
    · have modelAligned := isAligned1_false va n width aligned
      obtain ⟨_, final, completed, post⟩ :=
        memSet2_unalignedQ_run false value scope store memory width aligned quantity
        little (by simpa only [modelAligned] using chunks) noHalves
      obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
      exact Or.inl ⟨final, completed, regs⟩
    · have modelAligned : IsAligned__1 va n = true :=
        isAligned1_of va n (by omega) (by unfold isAligned at aligned; simpa using aligned)
      obtain ⟨_, final, completed, post⟩ :=
        memSet2_alignedTransfer_run false false value scope store.gpr
        store.plain.2.1 memory width aligned quantity (by simp)
        little (by simpa only [modelAligned] using chunks) noHalves
      obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post
      exact Or.inl ⟨final, completed, regs⟩
  · exact Or.inr
      (memSet2_data_quantity_fault_taken scope store memory noHalves value false width quantity
          little
      (translateData_fault_taken scope store.gpr (IsAligned__1 va n) faults entry))

theorem memSet2_quantity_data_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
        (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntry s acc) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final) ∨
    (∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ()))
     final) :=
      by
  rcases memSet2_quantity_data_normal_or_fault_regs scope store memory noHalves value width quantity
      little ram entry with ⟨final, completed, _⟩ | fault
  · exact Or.inl ⟨final, completed⟩
  · exact Or.inr fault

theorem memSet2_quantity_normal_or_fault {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc) (memory : MemPremises s)
    (gpr : acc.acctype = .AccessType_GPR) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntry s acc) :
    (∃ final, Mem_set__2 va n acc false false value s = .ok () final) ∨
    (∃ final, Mem_set__2 va n acc false false value s = .error (.User (.Error_ExceptionTaken ()))
     final) :=
  memSet2_quantity_data_normal_or_fault scope store memory (by rw [gpr]; rfl) value width
    quantity little ram entry


end IsaWitness.Std.Translate.Proof

end
