/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveTransferNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusivePayloadNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveMonitorNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ExclusiveTransferNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescAtomicEL0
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescAtomicEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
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
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Ordered
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Ordered.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AtomicReads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Exclusive
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ReleaseMemoryExecuteBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclStoreCU IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Exception
    IsaWitness.Std.Regime
open IsaWitness.Std.Forms.LoadStore.Exclusive

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep
set_option maxHeartbeats 1600000
private theorem exclusiveLoadDecodeBtt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {spec : BtiStep.ExecSpec F}
    (dispatch : BtiStep.DecodeEq encode body form.seeIndex []) (execute : MemStep.ExecEqM body spec)
        (source : ∀ x, BttKeep (body x))
    (x : F) (s : State) (rn rt : BitVec 5) (acquire : Bool) (dsz : Nat)
    (program : spec.prog x = exclLoadSingleProg acquire dsz dsz rn rt)
    (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState form [] s))
    (ordinary : let cut := loadDecodeState form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclLoadSingleProg acquire dsz dsz rn rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step
    (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_
    (source x) taken
  dsimp only
  intro guard
  let cut := loadDecodeState form [] s
  have result := execute x cut (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))
  rw [program] at result
  exact result.symm ▸ ordinary guard

private theorem exclusiveCuBtt (site : Nat) (overlap bti : Bool) (k : Bool → Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = bti)
    (entry : ∀ t, t.regs = s.regs → TakenBtiEdge t)
    (h0 : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1)
    (ordinary : let t := if overlap then bumpState site s else s
      KeepsBtt (k overlap).run t ∧ NoSee ((k overlap).run t)) :
    KeepsBtt (cuStep site overlap bti k).run s ∧ NoSee ((cuStep site overlap bti k).run s) := by
  cases overlap
  · exact ordinary
  · let after := bumpState site s
    have isBti : featureAt after.regs .FEAT_BTI = bti := (bump_regs site s) ▸ feature
    let choice : Undef Int := .range 0 2
    have valid : choice.Safe := by change (0 : Int) ≤ 2; decide
    obtain ⟨rank, draw⟩ := undef_pure choice valid (nextLabel site s) after
    let selected := match pairAction rank with
      | .stop => EodCases.eodW bti (.raise fun _ => .Error_ExceptionTaken ())
      | .undefined => EodCases.eodW bti (.raise fun _ => .Error_Undefined ())
      | .transfer unknown => k unknown
    have result : (cuStep site true bti k).run s = selected.run after := by
      simp only [cuStep, ite_true, Prog.run_choose]
      rw [show (Undef.range 0 2) = choice from rfl, draw]
      rfl
    refine keepsAndClean_of_eq result (fun h => h) ?_
    dsimp only [selected]
    split
    · exact eodProgram_keepsBtt bti (.raise fun _ => .Error_ExceptionTaken ()) after isBti
        (entry after (bump_regs _ _)) h0 a64 (fun _ => ⟨fun h => h, rfl⟩)
    · exact eodProgram_keepsBtt bti (.raise fun _ => .Error_Undefined ()) after isBti
        (entry after (bump_regs _ _)) h0 a64 (fun _ => ⟨fun h => h, rfl⟩)
    · rename_i unknown picked
      have actual : unknown = true := by
        unfold pairAction at picked
        split at picked
        · cases picked
        · split at picked <;> cases picked
          rfl
      subst unknown
      exact ordinary

private theorem exclusiveStoreDecodeBtt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {decode : Bool → F → Prog}
    (dispatch : EodCases.DecodeEq form encode decode [])
    (x : F) (s : State) (rn rs rt : BitVec 5) (release : Bool) (dsz : Nat)
        (dszValid : dsz = 32 ∨ dsz = 64)
    (program : ∀ b, decode b x = exclStoreCUProg b release dsz rn rs rt)
    (ready : UserReady form s) (step : StepReady s)
    (taken : ∀ t, t.regs = (loadDecodeState form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState form [] s
      let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclStoreSingleProg release dsz rnUnknown (rs.toNat == rt.toNat) rn rs rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let flag := featureAt s.regs .FEAT_BTI
  let decoded := loadDecodeState form [] s
  let afterRt := if rs.toNat == rt.toNat then bumpState 1193 decoded else decoded
  let cut := if (rs.toNat == rn.toNat) && (rn.toNat != 31) then bumpState 1190 afterRt else afterRt
  have result : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s = (decode flag x).run
      decoded := by
    simpa only [decoded, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
      using dispatch flag real x s.regs._PC.toNat s ready rfl
  refine decodeProgram_keepsBtt _ s step.off _ decoded result (fun h => h) ?_
  have decodedFeature : featureAt decoded.regs .FEAT_BTI = flag := by
    dsimp only [decoded, loadDecodeState]
    rw [BtiStep.bumpsState_regs]
    rfl
  have rtRegs : afterRt.regs = decoded.regs := by dsimp only [afterRt]; split <;> rfl
  have endRegs : cut.regs = afterRt.regs := by dsimp only [cut]; split <;> rfl
  rw [program]
  unfold exclStoreCUProg
  let rtUnknown := rs.toNat == rt.toNat
  let rnUnknown := (rs.toNat == rn.toNat) && (rn.toNat != 31)
  refine exclusiveCuBtt _ rtUnknown flag _ decoded decodedFeature taken ⟨step.user.el0, step.btt⟩
      step.user.aarch64 ?_
  dsimp only
  refine exclusiveCuBtt _ rnUnknown flag _ afterRt (rtRegs ▸ decodedFeature)
    (fun t same => taken t (same.trans rtRegs))
        (by unfold AtEL0; rw [rtRegs]; exact ⟨step.user.el0, step.btt⟩)
            (rtRegs.symm ▸ step.user.aarch64) ?_
  dsimp only
  have same := endRegs.trans rtRegs
  have ctl : AtEL0 cut := by unfold AtEL0; rw [same]; exact ⟨step.user.el0, step.btt⟩
  refine eodProgram_keepsBtt flag _ cut ((endRegs.trans rtRegs) ▸ decodedFeature) (taken cut same)
      ctl (same.symm ▸ step.user.aarch64) ?_
  intro guard
  have feature := (endRegs.trans rtRegs) ▸ decodedFeature
  have ds : dsz = 32 ∨ dsz = 64 := dszValid
  have hm : MemReady cut := memReady_regs same (memReady_decode _ _ (memReady_of ready))
  have executed := exclStoreSingle_run release dsz dsz dsz (by omega) rnUnknown rtUnknown rn rs rt
      31#5 cut hm
  refine ⟨?_, ordinary (guard.imp (fun no => feature.trans no) id)⟩
  intro started
  rw [← executed]
  exact toKeeps
      (BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _ _ _ _ _
       _ _ _) cut started

theorem ldxr_btt {real : Type} [SailReal real] (x : LDXR.Fields) (s : State)
    (ready : UserReady LDXR.form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState LDXR.form [] s))
    (ordinary : let cut := loadDecodeState LDXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclLoadSingleProg false (LDXR.dsz x) (LDXR.dsz x) x.Rn x.Rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDXR.encode x)) s :=
  exclusiveLoadDecodeBtt LDXR.decode_eq LDXR.exec_eq
    (fun _ => BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _
     _ _ _ _ _ _ _)
    x s x.Rn x.Rt false (LDXR.dsz x) rfl ready step taken ordinary

theorem ldaxr_btt {real : Type} [SailReal real] (x : LDAXR.Fields) (s : State)
    (ready : UserReady LDAXR.form s) (step : StepReady s)
    (taken : TakenBtiEdge (loadDecodeState LDAXR.form [] s))
    (ordinary : let cut := loadDecodeState LDAXR.form [] s
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclLoadSingleProg true (LDAXR.dsz x) (LDAXR.dsz x) x.Rn x.Rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (LDAXR.encode x)) s :=
  exclusiveLoadDecodeBtt LDAXR.decode_eq LDAXR.exec_eq
    (fun _ => BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_exclusive_single _ _ _ _ _ _
     _ _ _ _ _ _ _)
    x s x.Rn x.Rt true (LDAXR.dsz x) rfl ready step taken ordinary

theorem stxr_btt {real : Type} [SailReal real] (x : STXR.Fields) (s : State)
    (ready : UserReady STXR.form s) (step : StepReady s)
    (taken : ∀ t, t.regs = (loadDecodeState STXR.form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState STXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclStoreSingleProg false (STXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
              x.Rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STXR.encode x)) s := by
  have bits : STXR.dsz x = 32 ∨ STXR.dsz x = 64 := by
    unfold STXR.dsz
    split <;> decide
  exact exclusiveStoreDecodeBtt STXR.decode_eq x s x.Rn x.Rs x.Rt false (STXR.dsz x)
    bits (fun _ => rfl) ready step taken ordinary

theorem stlxr_btt {real : Type} [SailReal real] (x : STLXR.Fields) (s : State)
    (ready : UserReady STLXR.form s) (step : StepReady s)
    (taken : ∀ t, t.regs = (loadDecodeState STLXR.form [] s).regs → TakenBtiEdge t)
    (ordinary : let decoded := loadDecodeState STLXR.form [] s
      let afterRt := if x.Rs.toNat == x.Rt.toNat then bumpState 1193 decoded else decoded
      let rnUnknown := (x.Rs.toNat == x.Rn.toNat) && (x.Rn.toNat != 31)
      let cut := if rnUnknown then bumpState 1190 afterRt else afterRt
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
      NoSee ((exclStoreSingleProg true (STLXR.dsz x) rnUnknown (x.Rs.toNat == x.Rt.toNat) x.Rn x.Rs
              x.Rt).run cut)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (STLXR.encode x)) s := by
  have bits : STLXR.dsz x = 32 ∨ STLXR.dsz x = 64 := by
    unfold STLXR.dsz
    split <;> decide
  exact exclusiveStoreDecodeBtt STLXR.decode_eq x s x.Rn x.Rs x.Rt true (STLXR.dsz x)
    bits (fun _ => rfl) ready step taken ordinary

end IsaWitness.Std.UserView.Decode
end
