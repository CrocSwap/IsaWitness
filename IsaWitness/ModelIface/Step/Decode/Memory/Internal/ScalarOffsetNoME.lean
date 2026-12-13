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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.MemStep

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open Forms.LoadStore.LdrbImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate LDRB form. -/
theorem ldrbImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4480, 4481, 4482] s)))
    (memory : let decoded := loadDecodeState form [4480, 4481, 4482] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4480, 4481, 4482] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine loadNoWriteback_decode_noME (sites := [4480, 4481, 4482]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4480, 4481, 4482] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrsbImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate LDRSB form. -/
theorem ldrsbImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4498, 4499, 4500] s)))
    (memory : let decoded := loadDecodeState form [4498, 4499, 4500] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4498, 4499, 4500] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine loadNoWriteback_decode_noME (sites := [4498, 4499, 4500]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4498, 4499, 4500] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrshImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate LDRSH form. -/
theorem ldrshImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4507, 4508, 4509] s)))
    (memory : let decoded := loadDecodeState form [4507, 4508, 4509] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4507, 4508, 4509] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine loadNoWriteback_decode_noME (sites := [4507, 4508, 4509]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4507, 4508, 4509] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrswImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate LDRSW form. -/
theorem ldrswImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4516, 4517, 4518] s)))
    (memory : let decoded := loadDecodeState form [4516, 4517, 4518] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4516, 4517, 4518] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine loadNoWriteback_decode_noME (sites := [4516, 4517, 4518]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4516, 4517, 4518] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.StrbImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate STRB form. -/
theorem strbImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4534, 4535, 4536] s)))
    (memory : let decoded := loadDecodeState form [4534, 4535, 4536] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4534, 4535, 4536] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine storeNoWriteback_decode_noME (sites := [4534, 4535, 4536]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4534, 4535, 4536] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.StrhImmU in
/-- Actual decode and memory outcomes for the unsigned-immediate STRH form. -/
theorem strhImmU_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4543, 4544, 4545] s)))
    (memory : let decoded := loadDecodeState form [4543, 4544, 4545] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4543, 4544, 4545] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine storeNoWriteback_decode_noME (sites := [4543, 4544, 4545]) ready off 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4543, 4544, 4545] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.Ldurb in
/-- Actual decode and memory outcomes for the signed-offset unscaled LDURB form. -/
theorem ldurb_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4619, 4620, 4621] s)))
    (memory : let decoded := loadDecodeState form [4619, 4620, 4621] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4619, 4620, 4621] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4619, 4620, 4621] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact loadNoWriteback_decode_noME (sites := [4619, 4620, 4621]) ready off 4614 4615 (tc x)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch rfl stack memory bti

open Forms.LoadStore.Ldurh in
/-- Actual decode and memory outcomes for the signed-offset unscaled LDURH form. -/
theorem ldurh_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4622, 4623, 4624] s)))
    (memory : let decoded := loadDecodeState form [4622, 4623, 4624] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4622, 4623, 4624] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4622, 4623, 4624] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact loadNoWriteback_decode_noME (sites := [4622, 4623, 4624]) ready off 4614 4615 (tc x)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch rfl stack memory bti

open Forms.LoadStore.Ldursh in
/-- Actual decode and memory outcomes for the signed-offset unscaled LDURSH form. -/
theorem ldursh_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4628, 4629, 4630] s)))
    (memory : let decoded := loadDecodeState form [4628, 4629, 4630] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4628, 4629, 4630] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4628, 4629, 4630] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact loadNoWriteback_decode_noME (sites := [4628, 4629, 4630]) ready off 4614 4615 (tc x)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch rfl stack memory bti

open Forms.LoadStore.Ldursw in
/-- Actual decode and memory outcomes for the signed-offset unscaled LDURSW form. -/
theorem ldursw_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4631, 4632, 4633] s)))
    (memory : let decoded := loadDecodeState form [4631, 4632, 4633] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4614 4615 decoded)
            (loadAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4631, 4632, 4633] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4631, 4632, 4633] s
  let code := loadProg 4614 4615 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false false false
      (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapLD,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact loadNoWriteback_decode_noME (sites := [4631, 4632, 4633]) ready off 4614 4615 (tc x)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x)
        (by unfold dbytes dsz; decide) dispatch rfl stack memory bti

open Forms.LoadStore.Sturb in
/-- Actual decode and memory outcomes for the signed-offset unscaled STURB form. -/
theorem sturb_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4640, 4641, 4642] s)))
    (memory : let decoded := loadDecodeState form [4640, 4641, 4642] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
            (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4640, 4641, 4642] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4640, 4641, 4642] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact storeNoWriteback_decode_noME (sites := [4640, 4641, 4642]) ready off 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch rfl stack memory bti

open Forms.LoadStore.Sturh in
/-- Actual decode and memory outcomes for the signed-offset unscaled STURH form. -/
theorem sturh_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4614 4615 (loadDecodeState form [4643, 4644, 4645] s)))
    (memory : let decoded := loadDecodeState form [4643, 4644, 4645] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4614 4615 decoded)
            (storeAccess 4614 4615 (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4643, 4644, 4645] s)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4643, 4644, 4645] s
  let code := storeProg 4614 4615 (dsz x) x.Rn x.Rt (offset x) false false false false (tc x)
  let flag := featureAt s.regs .FEAT_BTI
  have prepared : MemReady after := memReady_decode form.seeIndex _ (memReady_of ready)
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => code.run) after := by
    rw [decode_eq flag real x _ s ready rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps, D, wbOverlapST,
      Bool.false_eq_true, ite_false]
    exact (EodCases.eod_bind flag code.run code after feature prepared.nRW prepared.aa64el0 rfl).symm
  exact storeNoWriteback_decode_noME (sites := [4643, 4644, 4645]) ready off 4614 4615 (tc x)
    (dsz x) x.Rn x.Rt (offset x) dispatch rfl stack memory bti

end IsaWitness.Std.UserView.Decode
end
