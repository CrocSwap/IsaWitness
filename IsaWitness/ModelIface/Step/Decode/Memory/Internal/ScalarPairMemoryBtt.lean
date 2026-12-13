/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairNoME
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
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std.UserView.Btt IsaWitness.Std.Regime IsaWitness.Std.MemStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.Mem.Store

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000 in
private theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_general_post_idx
    (datasize : Nat) (memop : MemOp) (n : Nat)
  (nontemporal : Bool) (offset : BitVec 64) (postindex rt_unknown is_signed : Bool) (t t2 : Nat)
  (tagchecked wb_unknown wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_general_post_idx datasize
             memop n nontemporal offset postindex rt_unknown is_signed t t2 tagchecked wb_unknown
                 wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_general_post_idx
  btt_free


end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option Elab.async false


open Forms.LoadStore.StpOffset in
/-- The actual signed-offset pair store, including its BTI and stack entries. -/
theorem stpOffset_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry x.Rn (pairBaseState (loadDecodeState form [] s)))
    (memory : let decoded := loadDecodeState form [] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        PairStoreReady x.Rn x.Rt x.Rt2 (dsz x) (offset x) (pairBaseState decoded)
            (pairStoreAccess (tc x) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let b := featureAt s.regs .FEAT_BTI
  let code := pairStoreProg (dsz x) x.Rn x.Rt x.Rt2 (offset x) false false false false (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt after.regs .FEAT_BTI = b := by rw [regs]; rfl
  have dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      (EodCases.eodW b code).run after := by
    rw [decode_eq b real x _ s ready rfl]
    rfl
  refine decodeProgram_keepsBtt _ s step.off _ after dispatch (fun _ => step.btt)
    (eodProgram_keepsBtt b code after feature bti ⟨step.user.el0, step.btt⟩ step.user.aarch64 ?_)
  intro ordinary
  have checked := pairStoreProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) after
    (by rw [regs]; exact lse) stack (memory (by rwa [feature]))
  refine ⟨?_, (noME_noSee_of_checked checked).2⟩
  have cfg : MemReady after := memReady_decode form.seeIndex [] (memReady_of ready)
  have exactRun : execBody x false after = code.run after :=
    exec x false after cfg
  have source : BttKeep (execBody x false) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_general_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← exactRun]
  exact toKeeps source after branch


open Forms.LoadStore.LdpOffset in
/-- The actual signed-offset pair load, including the equal-destination decoder outcomes. -/
theorem ldpOffset_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (lse : featureAt s.regs .FEAT_LSE2 = true)
    (stack : LoadStackEntry x.Rn (pairBaseState (ldpEntryState x s)))
    (memory : let cut := ldpEntryState x s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        PairLoadReady x.Rn (dsz x) (offset x) (pairBaseState cut) (pairLoadAccess (tc x) cut))
    (bti : TakenBtiEdge (ldpEntryState x s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := loadDecodeState form [] s
  let cut := ldpEntryState x s
  let b := featureAt s.regs .FEAT_BTI
  let code rtU := pairLoadProg (dsz x) false x.Rn x.Rt x.Rt2 (offset x) false false false rtU (tc x)
  have regs : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have cutRegs : cut.regs = after.regs := by
    unfold cut ldpEntryState
    split
    · exact bump_regs _ _
    · rfl
  have feature : featureAt cut.regs .FEAT_BTI = b := by rw [cutRegs, regs]; rfl
  have width : pbytes2 (dsz x) = 8 ∨ pbytes2 (dsz x) = 16 := by unfold dsz; split <;> decide
  have frame : BttNotReset after.regs → BttNotReset cut.regs := fun hb => cutRegs.symm ▸ hb
  have hCut : AtEL0 cut := by unfold AtEL0; rw [cutRegs, regs]; exact ⟨step.user.el0, step.btt⟩
  have aCut : cut.regs.PSTATE.nRW = 0#1 := by rw [cutRegs, regs]; exact step.user.aarch64
  have live (rtU : Bool) : KeepsBtt (EodCases.eodW b (code rtU)).run cut ∧ NoSee
      ((EodCases.eodW b (code rtU)).run cut) :=
    by
    refine eodProgram_keepsBtt b _ cut feature bti hCut aCut fun ordinary => ?_
    have checked := pairLoadProg_checked (dsz x) x.Rn x.Rt x.Rt2 (offset x) (tc x) rtU cut
      (by rw [cutRegs, regs]; exact lse) width stack (memory (by rwa [feature]))
    refine ⟨?_, (noME_noSee_of_checked checked).2⟩
    have base : MemReady after := memReady_decode form.seeIndex [] (memReady_of ready)
    have cfg : MemReady cut := memReady_regs cutRegs base
    have exactRun : execBody x rtU false false cut = (code rtU).run cut :=
      exec x rtU false false cut cfg
    have source : BttKeep (execBody x rtU false false) := by
      unfold execBody
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_general_post_idx
        _ _ _ _ _ _ _ _ _ _ _ _ _
    intro branch
    rw [← exactRun]
    exact toKeeps source cut branch
  have dispatch := decode_eq b real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off (D b x) after dispatch (fun _ => step.btt) ?_
  by_cases overlap : ovLDP x = true
  · let chooser : Undef Int := .range 0 2
    have safe : chooser.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨v, draw⟩ := undef_pure chooser safe (nextLabel 1197 after) (bumpState 1197 after)
    have atCut : cut = bumpState 1197 after :=
      by simp only [cut, ldpEntryState, overlap, ite_true, after]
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
    refine keepsAndClean_of_eq runEq frame ?_
    cases selected : Sail.Int.toNatChecked v with
    | zero =>
      exact eodProgram_keepsBtt b nopProg cut feature bti hCut aCut
          (fun _ => ⟨fun hb => hb, by first
          | trivial
          | rfl⟩)
    | succ k =>
      cases k
      · exact eodProgram_keepsBtt b undefProg cut feature bti hCut aCut
          (fun _ => ⟨fun hb => hb, rfl⟩)
      · exact live true
  · have atCut : cut = after := by simp only [cut, ldpEntryState, ite_eq_right overlap, after]
    apply keepsAndClean_of_eq (b := (EodCases.eodW b (code false)).run) (t := cut) ?_ frame
        (live false)
    simp only [D, ovWB, pairOverlapLD, Bool.false_eq_true, ite_false, ldpOverlap,
               ite_eq_right overlap, atCut, code]


end IsaWitness.Std.UserView.Decode
end
