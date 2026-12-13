/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarPairDecodeBttSources
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairIndexNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdpswNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdpswNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.LoadStore.Pair
public import IsaWitness.ModelIface.Arch.Interface.Defs.LoadStore.Pair.Defs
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

open IsaWitness.Std.UserView.Decode
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 1600000
open Forms.LoadStore.LdpPost in
theorem ldpPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) true (pairBaseState cut)
            (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU wbU wb := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) true wb wbU rtU
      (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [pairIndexLoadEntry_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (pairOverlapLD flag (ovWB x) (ovLDP x) true body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine boundProgram_btt (form := form) _ s step _ after dispatch
    ((binding x).dispatch real _ s (BtiStep.ready_see form s ready))
    (BttAuto.ArmFull.Functions.decode_ldp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn
     x.Rt2 x.imm7 0b1#1 (x.sf +++ 0b0#1)) (pairIndexOverlap_noME flag _ _ body after feature
         earlyBti bodyBti ?_)
  intro rtU wbU wb
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU true wb wbU cut
    (by rw [pairIndexLoadEntry_regs, regs]; exact lse) (by unfold dsz; split <;> decide)
    stack (memory (by rwa [featureCut]))


open Forms.LoadStore.LdpPre in
theorem ldpPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexLoadReady x.Rn (dsz x) (offset x) false (pairBaseState cut)
            (pairLoadAccess (tc x) cut))
    (earlyBti : TakenBtiEdge (indexedEodState 1208 (ovWB x) (loadDecodeState form [] s)))
    (bodyBti : TakenBtiEdge (pairIndexLoadEntry (ovWB x) (ovLDP x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := pairIndexLoadEntry (ovWB x) (ovLDP x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU wbU wb := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false wb wbU rtU
      (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [pairIndexLoadEntry_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (pairOverlapLD flag (ovWB x) (ovLDP x) true body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine boundProgram_btt (form := form) _ s step _ after dispatch
    ((binding x).dispatch real _ s (BtiStep.ready_see form s ready))
    (BttAuto.ArmFull.Functions.decode_ldp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn
     x.Rt2 x.imm7 0b1#1 (x.sf +++ 0b0#1)) (pairIndexOverlap_noME flag _ _ body after feature
         earlyBti bodyBti ?_)
  intro rtU wbU wb
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU false wb wbU cut
    (by rw [pairIndexLoadEntry_regs, regs]; exact lse) (by unfold dsz; split <;> decide)
    stack (memory (by rwa [featureCut]))


open Forms.LoadStore.StpPost in
theorem stpPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) true rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) true true false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [indexedEodState_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (ovST x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine boundProgram_btt (form := form) _ s step _ after dispatch
    ((binding x).dispatch real _ s (BtiStep.ready_see form s ready))
    (BttAuto.ArmFull.Functions.decode_stp_gen_aarch64_instrs_memory_pair_general_post_idx x.Rt x.Rn
     x.Rt2 x.imm7 0b0#1 (x.sf +++ 0b0#1)) (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) true rtU cut
    (by rw [indexedEodState_regs, regs]; exact lse) stack (memory rtU (by rwa [featureCut]))


open Forms.LoadStore.StpPre in
theorem stpPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      LoadStackEntry x.Rn (pairBaseState cut))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (ovST x) (loadDecodeState form [] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairIndexStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) false rtU (pairBaseState cut)
          (pairStoreAccess (tc x) cut))
    (bti : TakenBtiEdge (indexedEodState 1209 (ovST x) (loadDecodeState form [] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := indexedEodState 1209 (ovST x) after
  let flag := featureAt s.regs .FEAT_BTI
  let body rtU := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false true false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = flag := by rw [regs]; rfl
  have featureCut : featureAt cut.regs .FEAT_BTI = flag := by
    rw [indexedEodState_regs]
    exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (ovST x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine boundProgram_btt (form := form) _ s step _ after dispatch
    ((binding x).dispatch real _ s (BtiStep.ready_see form s ready))
    (BttAuto.ArmFull.Functions.decode_stp_gen_aarch64_instrs_memory_pair_general_pre_idx x.Rt x.Rn
     x.Rt2 x.imm7 0b0#1 (x.sf +++ 0b0#1)) (storeIndexOverlap_noME flag _ body after feature bti ?_)
  intro rtU
  dsimp only
  intro ordinary
  apply noME_noSee_of_checked
  exact pairIndexStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) false rtU cut
    (by rw [indexedEodState_regs, regs]; exact lse) stack (memory rtU (by rwa [featureCut]))


open Forms.LoadStore.LdpswOffset in
theorem ldpswOffset_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn (pairBaseState (ldpswEntryState x s)))
    (memory : let cut := ldpswEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      ∀ base before, SimdMemoryAddress x.Rn (pairBaseState cut) base before →
        SignedPairReadReady (base + offset x) (pairLoadAccess (tc x) cut) before)
    (bti : TakenBtiEdge (ldpswEntryState x s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := ldpswEntryState x s
  let b := featureAt s.regs .FEAT_BTI
  let code rtU := pairLoadProg (dsz x) true x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have cutRegs : cut.regs = after.regs := by
    unfold cut ldpswEntryState
    split
    · exact bump_regs _ _
    · rfl
  have feature : featureAt cut.regs .FEAT_BTI = b := by rw [cutRegs, regs]; rfl
  have live (rtU : Bool) : NoME (EodCases.eodW b (code rtU)).run cut ∧ NoSee
      ((EodCases.eodW b (code rtU)).run cut) :=
    by
    exact eodProgram_noME b _ cut feature bti (fun ordinary => noME_noSee_of_checked
      (ldpswBody_checked x rtU cut stack (memory (by rwa [feature]))))
  have dispatch := decode_eq b real x s.regs._PC.toNat s ready rfl
  refine boundProgram_btt (form := form) _ s step (D b x) after dispatch
    ((binding x).dispatch real _ s (BtiStep.ready_see form s ready))
    (BttAuto.ArmFull.Functions.decode_ldpsw_aarch64_instrs_memory_pair_general_offset x.Rt x.Rn
     x.Rt2 x.imm7 0b1#1 0b01#2) ?_
  by_cases overlap : ovLDP x = true
  · let chooser : Undef Int := .range 0 2
    have safe : chooser.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨v, draw⟩ := undef_pure chooser safe (nextLabel 1197 after) (bumpState 1197 after)
    have atCut : cut = bumpState 1197 after :=
      by simp only [cut, ldpswEntryState, overlap, ite_true, after]
    have runEq : (D b x).run after =
        ((match Sail.Int.toNatChecked v with
          | 0 => EodCases.eodW b nopProg
          | 1 => EodCases.eodW b undefProg
          | _ => EodCases.eodW b (code true)).run cut) := by
      simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap, overlap,
                 ite_true,
        Prog.run_choose, atCut]
      rw [show (Undef.range 0 2) = chooser from rfl, draw]
      rfl
    refine outcomes_of_eq runEq ?_
    cases selected : Sail.Int.toNatChecked v with
    | zero =>
      exact eodProgram_noME b nopProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
    | succ k =>
      cases k
      · exact eodProgram_noME b undefProg cut feature bti (fun _ => noME_noSee_of_checked (by rfl))
      · exact live true
  · have atCut : cut = after := by simp only [cut, ldpswEntryState, ite_eq_right overlap, after]
    apply outcomes_of_eq (b := (EodCases.eodW b (code false)).run) (t := cut) ?_ (live false)
    simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap,
               ite_eq_right overlap, atCut, code]


end IsaWitness.Std.UserView.Decode
end
