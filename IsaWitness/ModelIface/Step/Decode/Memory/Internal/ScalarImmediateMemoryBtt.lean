/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarOffsetNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StrNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Writeback
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Writeback.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Reads.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.WbDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.WbDecode.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Effects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Effects.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! The exact selected decoder and its ordinary or BTI outcome for immediate GPR memory forms. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.MemStep IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

/-- Carry a source execute BTT proof through the exact ordinary or BTI edge. -/
theorem btt_of_bti_source {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {body : F → SailM Unit} {sites : List Nat}
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}))
    (ordinary : let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
      (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) → NoSee (body x after))
    (source : BttKeep (body x))
    (taken : TakenBtiEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs}
  have preserved : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have branch : BttNotReset after.regs := by rw [preserved]; exact step.btt
  rcases decodeA64_bti_outcome_at x s ready dispatch with ⟨guard, out⟩ | ⟨bti, fault, out⟩
  · have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
      out.symm ▸ ordinary guard
    have route := (decodeExecute_eq_of_noSee (encode x) s step.off clean).trans out
    intro _
    rw [route]
    exact toKeeps source after branch
  · obtain ⟨e, t, entered, noRetry⟩ := (takenBtiEdge_iff after).1 taken bti fault
    have h0 : AtEL0 after := by
      unfold AtEL0
      rw [preserved]
      exact ⟨step.user.el0, step.btt⟩
    have h64 : after.regs.PSTATE.nRW = 0#1 := by rw [preserved]; exact step.user.aarch64
    have kept := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits after) after h0 h64
    rw [entered] at kept
    have raw : (__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s =
        .error (.User e) t := by rw [out, EStateM.bind, entered]
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) :=
        by
      rw [raw]
      exact noRetry
    have route := (decodeExecute_eq_of_noSee (encode x) s step.off clean).trans raw
    exact keepsBtt_of_a64EL0OK (route.symm ▸ kept)

theorem loadNoWriteback_decode_btt {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (step : StepReady s) (source : BttKeep body)
    (first second : Nat) (tag : Bool) (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5)
        (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadProg first second dsz regsize signed Rn Rt offset false false false tag).run
          (loadDecodeState form sites s))
    (stackEntry : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady Rn (dbytes dsz) offset (loadBaseState first second decoded)
            (loadAccess first second tag decoded))
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  refine btt_of_bti_source (encode := fun _ => word) (body := fun _ => body)
    () s ready step dispatch ?_ source bti
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have prepared : MemReady decoded := memReady_decode form.seeIndex sites (memReady_of ready)
  have spFault : LoadStackEntry Rn (loadBaseState first second decoded) := stackEntry
  have leaf := memoryReady ordinary
  unfold LoadReadReady at leaf
  have memoryRun (spOK : Rn.toNat = 31 → spBad (loadBaseState first second decoded).regs = false) :
      let atBase := loadBaseState first second decoded
      let atRead := if Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 Rn atRead.regs
      let action :=
        (Mem.Call.read (base + offset) (dbytes dsz) (loadAccess first second tag decoded)).run
      (∃ data u, action atRead = .ok data u) ∨
        ∃ u, action atRead = .error (.User (.Error_ExceptionTaken ())) u := by
    obtain ⟨_, readReady⟩ := leaf spOK
    exact readReady.normalOrFault_ofWidth rfl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl width
  suffices safe : Checked (body decoded) from
      (noME_noSee_of_checked (s := decoded) (act := body) safe).2
  rw [execution]
  refine loadNoWritebackProg_checked first second tag dsz regsize signed Rn Rt offset decoded
      spFault ?_ ?_
  · intro useSP goodSP
    apply checkedOfRead
    simpa only [useSP, ite_true] using memoryRun (fun _ => goodSP)
  · intro useGPR
    apply checkedOfRead
    simpa only [ite_eq_right useGPR]
        using memoryRun (fun impossible => False.elim (useGPR impossible))

private theorem loadU_decode_btt {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (step : StepReady s) (source : BttKeep body)
    (dsz regsize : Nat) (signed : Bool) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (width : dbytes dsz = 1 ∨ dbytes dsz = 2 ∨ dbytes dsz = 4 ∨ dbytes dsz = 8 ∨ dbytes dsz = 16)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (loadUProg dsz regsize signed Rn Rt offset).run (loadDecodeState form sites s))
    (stackEntry : LoadUStackEntry Rn (loadDecodeState form sites s))
    (memoryReady : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady Rn (dbytes dsz) offset decoded)
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s :=
  loadNoWriteback_decode_btt ready step source 4463 4464 (Rn.toNat != 31) dsz regsize signed
    Rn Rt offset width dispatch
    (by simpa only [loadUProg, loadProg, wbTail, Bool.false_eq_true, ite_false] using execution)
    stackEntry memoryReady bti

open Forms.LoadStore.LdrImmU in
theorem ldrImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (stackEntry : LoadUStackEntry x.Rn (ldrDecodeState s))
    (memory : let decoded := ldrDecodeState s
      let atBase := loadUBaseState decoded
      let atRead := if x.Rn.toNat = 31 then spCheckState atBase else atBase
      let base := if x.Rn.toNat = 31 then atRead.regs.SP_EL0 else rd64 x.Rn atRead.regs
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
      (x.Rn.toNat = 31 → spBad atBase.regs = false) →
      ∃ c, PlainGprReadReady atRead (base + offset x) (dbytes (dsz x)) (loadUAccess x.Rn decoded) c)
    (btiTaken : let decoded := ldrDecodeState s
      featureAt decoded.regs .FEAT_BTI = true → btiFault decoded = true →
      ∃ u, AArch64_BranchTargetException (pcBits decoded) decoded =
        .error (.User (.Error_ExceptionTaken ())) u) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have width : dbytes (dsz x) = 2 ∨ dbytes (dsz x) = 4 ∨
      dbytes (dsz x) = 8 ∨ dbytes (dsz x) = 16 := by
    unfold dsz
    split <;> decide
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  exact loadU_decode_btt (sites := [4471, 4472, 4473]) ready step bodyKept (dsz x) (regsz x) false
      x.Rn x.Rt (offset x)
    (.inr width) (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4471, 4472, 4473] (memReady_of ready)))
    stackEntry memory (by
      rw [takenBtiEdge_iff]
      intro enabled fault
      obtain ⟨u, actual⟩ := btiTaken enabled fault
      exact ⟨_, u, actual, rfl⟩)


theorem storeNoWriteback_decode_btt {real : Type} [SailReal real] {form : Form} {s : State}
    {sites : List Nat} {word : BitVec 32} {body : SailM Unit}
    (ready : UserReady form s) (step : StepReady s) (source : BttKeep body)
    (first second : Nat) (tag : Bool) (dsz : Nat) (Rn Rt : BitVec 5) (offset : BitVec 64)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body) (loadDecodeState form sites s))
    (execution : body (loadDecodeState form sites s) =
      (storeProg first second dsz Rn Rt offset false false false false tag).run
          (loadDecodeState form sites s))
    (stack : LoadStackEntry Rn (loadBaseState first second (loadDecodeState form sites s)))
    (memory : let decoded := loadDecodeState form sites s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady Rn Rt dsz offset (loadBaseState first second decoded)
            (storeAccess first second tag decoded))
    (bti : TakenBtiEdge (loadDecodeState form sites s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  refine btt_of_bti_source (encode := fun _ => word) (body := fun _ => body)
    () s ready step dispatch ?_ source bti
  dsimp only
  intro ordinary
  let decoded := loadDecodeState form sites s
  have leaf := memory ordinary
  unfold StoreWriteReady at leaf
  refine (noME_noSee_of_checked (s := decoded) (act := body) ?_).2
  rw [execution]
  simp only [storeProg, Prog.run_bump, accGPRProg_run, storeDataProg, wbTail, Bool.false_eq_true,
             ite_false]
  refine baseProg_checked Rn _ (loadBaseState first second decoded) stack ?_ ?_
  · intro isSP goodSP
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [isSP, ite_true, storeAccess, loadDescriptorState,
                decoded] using leaf (fun _ => goodSP)
  · intro isGpr
    simp only [Prog.run_peek]
    apply writeAndSample_checked
    simpa only [ite_eq_right isGpr, storeAccess, loadDescriptorState,
                decoded] using leaf (fun impossible => False.elim (isGpr impossible))

open Forms.LoadStore.LdrhImmU in

theorem ldrhImmU_btt {real : Type} [SailReal real]
    (x : Fields) (s : State) (ready : UserReady form s) (step : StepReady s)
    (stack : LoadUStackEntry x.Rn (loadDecodeState form [4489, 4490, 4491] s))
    (memory : let decoded := loadDecodeState form [4489, 4490, 4491] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadUReadReady x.Rn (dbytes (dsz x)) (offset x) decoded)
    (bti : TakenBtiEdge (loadDecodeState form [4489, 4490, 4491] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  exact loadU_decode_btt (sites := [4489, 4490, 4491]) ready step bodyKept (dsz x) (regsz x) false
      x.Rn x.Rt (offset x)
    (.inr (.inl (by unfold dbytes dsz; decide +kernel)))
        (decode_eq real x _ s (BtiStep.ready_see form s ready))
    (exec_eq x _ (memReady_decode form.seeIndex [4489, 4490, 4491] (memReady_of ready)))
    stack memory bti

open Forms.LoadStore.LdrbImmU in

theorem ldrbImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4480, 4481, 4482] s)))
    (memory : let decoded := loadDecodeState form [4480, 4481, 4482] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4480, 4481, 4482] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine loadNoWriteback_decode_btt (sites := [4480, 4481, 4482]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) false x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4480, 4481, 4482] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrsbImmU in

theorem ldrsbImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4498, 4499, 4500] s)))
    (memory : let decoded := loadDecodeState form [4498, 4499, 4500] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4498, 4499, 4500] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine loadNoWriteback_decode_btt (sites := [4498, 4499, 4500]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4498, 4499, 4500] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrshImmU in

theorem ldrshImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4507, 4508, 4509] s)))
    (memory : let decoded := loadDecodeState form [4507, 4508, 4509] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4507, 4508, 4509] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine loadNoWriteback_decode_btt (sites := [4507, 4508, 4509]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4507, 4508, 4509] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.LdrswImmU in

theorem ldrswImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4516, 4517, 4518] s)))
    (memory : let decoded := loadDecodeState form [4516, 4517, 4518] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (offset x) (loadBaseState 4463 4464 decoded)
            (loadAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4516, 4517, 4518] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine loadNoWriteback_decode_btt (sites := [4516, 4517, 4518]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) (regsz x) true x.Rn x.Rt (offset x) (by unfold dbytes dsz; decide)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4516, 4517, 4518] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, loadUProg, loadProg, wbTail, Bool.false_eq_true,
              ite_false] using executed

open Forms.LoadStore.StrbImmU in

theorem strbImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4534, 4535, 4536] s)))
    (memory : let decoded := loadDecodeState form [4534, 4535, 4536] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4534, 4535, 4536] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine storeNoWriteback_decode_btt (sites := [4534, 4535, 4536]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4534, 4535, 4536] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.StrhImmU in

theorem strhImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4543, 4544, 4545] s)))
    (memory : let decoded := loadDecodeState form [4543, 4544, 4545] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
            (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4543, 4544, 4545] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine storeNoWriteback_decode_btt (sites := [4543, 4544, 4545]) ready step bodyKept 4463 4464
      (x.Rn.toNat != 31)
    (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4543, 4544, 4545] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed

open Forms.LoadStore.StrImmU in

theorem strImmU_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : LoadStackEntry x.Rn
     (loadBaseState 4463 4464 (loadDecodeState form [4525, 4526, 4527] s)))
    (memory : let decoded := loadDecodeState form [4525, 4526, 4527] s
      (featureAt decoded.regs .FEAT_BTI = false ∨ btiFault decoded = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (offset x) (loadBaseState 4463 4464 decoded)
          (storeAccess 4463 4464 (x.Rn.toNat != 31) decoded))
    (bti : TakenBtiEdge (loadDecodeState form [4525, 4526, 4527] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bodyKept : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      _ _ _ _ _ _ _ _ _ _ _ _ _
  refine storeNoWriteback_decode_btt (sites := [4525, 4526, 4527]) ready step bodyKept
    4463 4464 (x.Rn.toNat != 31) (dsz x) x.Rn x.Rt (offset x)
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) ?_ stack memory bti
  have executed := exec_eq x _
      (memReady_decode form.seeIndex [4525, 4526, 4527] (memReady_of ready))
  simpa only [loadDecodeState, execSpec, storeUProg, storeProg, storeDataProg, wbTail,
              Bool.false_eq_true, ite_false] using executed


end IsaWitness.Std.UserView.Decode
end
