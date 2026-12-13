/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryExecuteBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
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

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.UserView.Btt IsaWitness.Std.Regime IsaWitness.Std.MemStep
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem keepsAndClean_of_eq {α : Type} {a b : SailM α} {s t : State}
    (same : a s = b t) (frame : BttNotReset s.regs → BttNotReset t.regs)
    (kept : KeepsBtt b t ∧ NoSee (b t)) : KeepsBtt a s ∧ NoSee (a s) := by
  refine ⟨?_, same.symm ▸ kept.2⟩
  intro started
  rw [same]
  exact kept.1 (frame started)

theorem decodeProgram_keepsBtt {real : Type} [SailReal real] (word : BitVec 32) (s : State)
    (off : Debug.Off s) (p : Prog) (t : State)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s = p.run t)
    (frame : BttNotReset s.regs → BttNotReset t.regs)
    (checked : KeepsBtt p.run t ∧ NoSee (p.run t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  have clean : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat word s) := dispatch.symm ▸
      checked.2
  exact (keepsAndClean_of_eq ((decodeExecute_eq_of_noSee word s off clean).trans dispatch) frame
         checked).1

private theorem loadIndexOverlap_btt (b overlap : Bool) (body : Bool → Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge (indexedEodState 1208 overlap s))
    (h0 : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1)
    (execute : ∀ wb wbU, let cut := indexedEodState 1208 overlap s
      b = false ∨ btiFault cut = false → KeepsBtt (body wb wbU).run cut ∧ NoSee
          ((body wb wbU).run cut)) :
    KeepsBtt (wbOverlapLD b overlap body).run s ∧ NoSee ((wbOverlapLD b overlap body).run s) := by
  let cut := indexedEodState 1208 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have same : cut.regs = s.regs := indexedEodState_regs _ _ _
  have hCut : AtEL0 cut := by
    unfold AtEL0
    rw [same]
    exact h0
  have aCut : cut.regs.PSTATE.nRW = 0#1 := same.symm ▸ a64
  have frames : BttNotReset s.regs → BttNotReset cut.regs := fun hb => same.symm ▸ hb
  have runBody (wb wbU : Bool) :=
    eodProgram_keepsBtt b (body wb wbU) cut flag bti hCut aCut (execute wb wbU)
  cases overlap
  · simpa only [wbOverlapLD, indexedEodState, cut, Bool.false_eq_true,
                ite_false] using runBody true false
  · let choice : Undef Int := .range 0 3
    have valid : choice.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure choice valid (nextLabel 1208 s) (bumpState 1208 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => nopProg
      | 1 => undefProg
      | 2 => body true true
      | _ => body false false
    have result : (wbOverlapLD b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapLD, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = choice from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    refine keepsAndClean_of_eq result frames ?_
    have selectedLive (k : Nat) :
        KeepsBtt (EodCases.eodW b (match k with
          | 0 => nopProg | 1 => undefProg | 2 => body true true | _ => body false false)).run cut ∧
        NoSee ((EodCases.eodW b (match k with
          | 0 => nopProg | 1 => undefProg | 2 => body true true | _ => body false false)).run cut)
          := by
      rcases k with _ | _ | _ | k
      · exact eodProgram_keepsBtt b nopProg cut flag bti hCut aCut (fun _ => ⟨fun hb => hb, by first
          | trivial
          | rfl⟩)
      · exact eodProgram_keepsBtt b undefProg cut flag bti hCut aCut
          (fun _ => ⟨fun hb => hb, by first
          | trivial
          | rfl⟩)
      · exact runBody true true
      · exact runBody false false
    exact selectedLive (Sail.Int.toNatChecked v)

private theorem storeIndexOverlap_btt (b overlap : Bool) (body : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = b)
    (bti : TakenBtiEdge (indexedEodState 1209 overlap s))
    (h0 : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1)
    (execute : ∀ rtU, let cut := indexedEodState 1209 overlap s
      b = false ∨ btiFault cut = false → KeepsBtt (body rtU).run cut ∧ NoSee ((body rtU).run cut)) :
    KeepsBtt (wbOverlapST b overlap body).run s ∧ NoSee ((wbOverlapST b overlap body).run s) := by
  let cut := indexedEodState 1209 overlap s
  have flag : featureAt cut.regs .FEAT_BTI = b := by rw [indexedEodState_regs]; exact feature
  have same : cut.regs = s.regs := indexedEodState_regs _ _ _
  have hCut : AtEL0 cut := by
    unfold AtEL0
    rw [same]
    exact h0
  have aCut : cut.regs.PSTATE.nRW = 0#1 := same.symm ▸ a64
  have frames : BttNotReset s.regs → BttNotReset cut.regs := fun hb => same.symm ▸ hb
  have runBody (rtU : Bool) := eodProgram_keepsBtt b (body rtU) cut flag bti hCut aCut (execute rtU)
  cases overlap
  · simpa only [wbOverlapST, indexedEodState, cut, Bool.false_eq_true,
                ite_false] using runBody false
  · let choice : Undef Int := .range 0 3
    have valid : choice.Safe := by change (0 : Int) ≤ 3; decide
    obtain ⟨v, draw⟩ := undef_pure choice valid (nextLabel 1209 s) (bumpState 1209 s)
    let selected := match Sail.Int.toNatChecked v with
      | 0 => body false
      | 1 => nopProg
      | 2 => undefProg
      | _ => body true
    have result : (wbOverlapST b true body).run s = (EodCases.eodW b selected).run cut := by
      simp only [wbOverlapST, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 3) = choice from rfl, draw]
      dsimp only [selected, cut, indexedEodState, ite_true]
      generalize Sail.Int.toNatChecked v = rank
      rcases rank with _ | _ | _ | rank <;> rfl
    refine keepsAndClean_of_eq result frames ?_
    have selectedLive (k : Nat) :
        KeepsBtt (EodCases.eodW b (match k with
          | 0 => body false | 1 => nopProg | 2 => undefProg | _ => body true)).run cut ∧
        NoSee ((EodCases.eodW b (match k with
          | 0 => body false | 1 => nopProg | 2 => undefProg | _ => body true)).run cut) := by
      rcases k with _ | _ | _ | k
      · simpa only [wbOverlapST, indexedEodState, cut, Bool.false_eq_true,
                    ite_false] using runBody false
      · exact eodProgram_keepsBtt b nopProg cut flag bti hCut aCut (fun _ => ⟨fun hb => hb, by first
          | trivial
          | rfl⟩)
      · exact eodProgram_keepsBtt b undefProg cut flag bti hCut aCut
          (fun _ => ⟨fun hb => hb, by first
          | trivial
          | rfl⟩)
      · exact runBody true
    exact selectedLive (Sail.Int.toNatChecked v)


open Forms.LoadStore.LdrImmPost in

theorem ldrPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4465, 4466, 4467] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4465, 4466, 4467] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4465, 4466, 4467] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrImmPre in

theorem ldrPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4468, 4469, 4470] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4468, 4469, 4470] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4468, 4469, 4470] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrbImmPost in

theorem ldrbPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4474, 4475, 4476] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4474, 4475, 4476] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4474, 4475, 4476] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrbImmPre in

theorem ldrbPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4477, 4478, 4479] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4477, 4478, 4479] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4477, 4478, 4479] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrImmPost in

theorem strPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4519, 4520, 4521] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4519, 4520, 4521] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4519, 4520, 4521] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrImmPre in

theorem strPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4522, 4523, 4524] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4522, 4523, 4524] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4522, 4523, 4524] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrbImmPost in

theorem strbPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4528, 4529, 4530] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4528, 4529, 4530] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4528, 4529, 4530] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrbImmPre in

theorem strbPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4531, 4532, 4533] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4531, 4532, 4533] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4531, 4532, 4533] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrhImmPost in

theorem ldrhPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4483, 4484, 4485] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4483, 4484, 4485] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4483, 4484, 4485] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrhImmPre in

theorem ldrhPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4486, 4487, 4488] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4486, 4487, 4488] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) false x.Rn x.Rt (offset x) false wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4486, 4487, 4488] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrsbImmPost in

theorem ldrsbPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4492, 4493, 4494] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4492, 4493, 4494] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4492, 4493, 4494] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrsbImmPre in

theorem ldrsbPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4495, 4496, 4497] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4495, 4496, 4497] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4495, 4496, 4497] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrshImmPost in

theorem ldrshPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4501, 4502, 4503] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4501, 4502, 4503] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4501, 4502, 4503] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrswImmPost in

theorem ldrswPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) true (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4510, 4511, 4512] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4510, 4511, 4512] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb wbU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) true wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4510, 4511, 4512] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrswImmPre in

theorem ldrswPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s))))
    (memory : let cut := indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515]
                                                           s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedLoadReadReady x.Rn (dbytes (dsz x)) (offset x) false (loadBaseState 4463 4464 cut)
          (loadAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1208 (overlap x) (loadDecodeState form [4513, 4514, 4515] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4513, 4514, 4515] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1208 (overlap x) after
  let body wb wbU := loadProg 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb wbU
      true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapLD flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (loadIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                         step.btt⟩ step.user.aarch64 ?_)
  intro wb wbU
  dsimp only
  intro ordinary
  have checked := indexLoadProg_noME 4463 4464 (dsz x) (regsz x) true x.Rn x.Rt (offset x) false wb
      wbU true
    (by unfold dbytes dsz; first | decide | split <;> decide) stack (memory (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4513, 4514, 4515] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x wb wbU cut = (body wb wbU).run cut := exec x wb wbU cut cfg
  have source : BttKeep (execBody x wb wbU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrhImmPost in

theorem strhPost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) true rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4537, 4538, 4539] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4537, 4538, 4539] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) true true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4537, 4538, 4539] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrhImmPre in

theorem strhPre_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
      (loadBaseState 4463 4464
       (indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s))))
    (memory : ∀ rtU, let cut := indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s)
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        IndexedStoreWriteReady x.Rn (dbytes (dsz x)) (offset x) false rtU
            (loadBaseState 4463 4464 cut)
          (storeAccess 4463 4464 true cut))
    (bti : TakenBtiEdge
     (indexedEodState 1209 (overlap x) (loadDecodeState form [4540, 4541, 4542] s))) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [4540, 4541, 4542] s
  let flag := featureAt s.regs .FEAT_BTI
  let cut := indexedEodState 1209 (overlap x) after
  let body rtU := storeProg 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true false rtU true
  have feature : featureAt after.regs .FEAT_BTI = flag := by
    dsimp only [after, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have atCut : featureAt cut.regs .FEAT_BTI = flag := by rw [indexedEodState_regs]; exact feature
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (wbOverlapST flag (overlap x) body).run after := by
    simpa only [after, loadDecodeState, D, body, BtiStep.decodePrefix, Prog.run_setRegs,
                BtiStep.run_bumps]
      using decode_eq flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (storeIndexOverlap_btt flag _ body after feature bti ⟨step.user.el0,
                                                          step.btt⟩ step.user.aarch64 ?_)
  intro rtU
  dsimp only
  intro ordinary
  have checked := indexStoreProg_noME 4463 4464 (dsz x) x.Rn x.Rt (offset x) false true rtU true
    stack (memory rtU (by rwa [atCut]))
  refine ⟨?_, checked.2⟩
  have afterCfg : MemReady after :=
    memReady_decode form.seeIndex [4540, 4541, 4542] (memReady_of ready)
  have cutRegs : cut.regs = after.regs := indexedEodState_regs _ _ _
  have cfg : MemReady cut := memReady_regs cutRegs afterCfg
  have actual : execBody x rtU cut = (body rtU).run cut := exec x rtU cut cfg
  have source : BttKeep (execBody x rtU) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


end IsaWitness.Std.UserView.Decode
end
