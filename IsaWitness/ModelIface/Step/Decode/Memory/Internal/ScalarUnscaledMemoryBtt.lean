/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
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
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarOffsetNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The exact selected decoder and its ordinary or BTI outcome for unscaled GPR memory forms. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000 in
theorem
    BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
    (dsz : Nat) (memop : MemOp) (n : Nat) (wback : Bool) (offset : BitVec 64) (postIndex : Bool)
    (regsize : Nat) (signed nontemporal : Bool) (t : Nat) (tagchecked unprivileged ordered : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      dsz memop n wback offset postIndex regsize signed nontemporal t tagchecked unprivileged
          ordered) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
  btt_free
end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open Forms.LoadStore.Ldur in

theorem ldur_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4616, 4617, 4618] s)))
    (memory : let decoded := loadDecodeState form [4616, 4617, 4618] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
          (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4616, 4617, 4618] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4616, 4617, 4618] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have config : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false false after config
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false false) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b (execBody x false false) code after feature config.nRW
           config.aa64el0 exactCode).symm
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  exact loadNoWriteback_decode_btt (sites := [4616, 4617, 4618]) ready step source
    4614 4615 (tc x) (dsz x) (regsz x) false x.Rn x.Rt (offset x) (.inr width) dispatch exactCode
        stack memory bti


open Forms.LoadStore.Stur in

theorem stur_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4637, 4638, 4639] s)))
    (memory : let decoded := loadDecodeState form [4637, 4638, 4639] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
          (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4637, 4638, 4639] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4637, 4638, 4639] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let b := featureAt s.regs .FEAT_BTI
  have cfg : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false after cfg
  have feature : featureAt after.regs .FEAT_BTI = b := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false) after := by
    rw [decode_eq b real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind b (execBody x false) code after feature cfg.nRW cfg.aa64el0 exactCode).symm
  exact storeNoWriteback_decode_btt (sites := [4637, 4638, 4639]) ready step source 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch exactCode stack memory bti


open Forms.LoadStore.Ldurb in

theorem ldurb_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4619, 4620, 4621] s)))
    (memory : let decoded := loadDecodeState form [4619, 4620, 4621] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4619, 4620, 4621] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4619, 4620, 4621] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact loadNoWriteback_decode_btt (sites := [4619, 4620, 4621]) ready step source 4614 4615 (tc x)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch exactCode stack memory bti


open Forms.LoadStore.Ldurh in

theorem ldurh_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4622, 4623, 4624] s)))
    (memory : let decoded := loadDecodeState form [4622, 4623, 4624] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4622, 4623, 4624] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4622, 4623, 4624] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact loadNoWriteback_decode_btt (sites := [4622, 4623, 4624]) ready step source 4614 4615 (tc x)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch exactCode stack memory bti


open Forms.LoadStore.Ldursh in

theorem ldursh_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4628, 4629, 4630] s)))
    (memory : let decoded := loadDecodeState form [4628, 4629, 4630] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4628, 4629, 4630] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4628, 4629, 4630] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact loadNoWriteback_decode_btt (sites := [4628, 4629, 4630]) ready step source 4614 4615 (tc x)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch exactCode stack memory bti


open Forms.LoadStore.Ldursw in

theorem ldursw_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4631, 4632, 4633] s)))
    (memory : let decoded := loadDecodeState form [4631, 4632, 4633] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4631, 4632, 4633] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4631, 4632, 4633] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact loadNoWriteback_decode_btt (sites := [4631, 4632, 4633]) ready step source 4614 4615 (tc x)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch exactCode stack memory bti


open Forms.LoadStore.Sturb in

theorem sturb_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4640, 4641, 4642] s)))
    (memory : let decoded := loadDecodeState form [4640, 4641, 4642] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
            (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4640, 4641, 4642] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4640, 4641, 4642] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact storeNoWriteback_decode_btt (sites := [4640, 4641, 4642]) ready step source 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch exactCode stack memory bti


open Forms.LoadStore.Sturh in

theorem sturh_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4643, 4644, 4645] s)))
    (memory : let decoded := loadDecodeState form [4643, 4644, 4645] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
            (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4643, 4644, 4645] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4643, 4644, 4645] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have source : BttKeep (execBody x false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal
      _ _ _ _ _ _ _ _ _ _ _ _ _
  have exactCode := exec x false after prepared
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => execBody x false) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag (execBody x false) code after feature prepared.nRW
           prepared.aa64el0 exactCode).symm
  exact storeNoWriteback_decode_btt (sites := [4643, 4644, 4645]) ready step source 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch exactCode stack memory bti


end IsaWitness.Std.UserView.Decode
end
