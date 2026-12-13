/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.RegisterOffsetNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.RegisterOffsetNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubExtend (kind)

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000 in
theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
    (datasize : Nat) (extend_type : ExtendType)
  (m : Nat) (memop : MemOp) (n : Nat) (nontemporal postindex : Bool) (regsize : Nat)
      (rt_unknown : Bool) (shift : Nat)
  (is_signed : Bool) (t : Nat) (tagchecked wb_unknown wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
             datasize extend_type m memop n nontemporal postindex regsize rt_unknown shift is_signed
                 t tagchecked wb_unknown wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
  btt_free


end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem eodProgram_keepsBtt (bti : Bool) (p : Prog) (s : State)
    (feature : featureAt s.regs .FEAT_BTI = bti) (taken : TakenBtiEdge s)
    (h0 : AtEL0 s) (a64 : s.regs.PSTATE.nRW = 0#1)
    (ordinary : bti = false ∨ btiFault s = false → KeepsBtt p.run s ∧ NoSee (p.run s)) :
    KeepsBtt (EodCases.eodW bti p).run s ∧ NoSee ((EodCases.eodW bti p).run s) := by
  cases bti
  · exact ordinary (.inl rfl)
  · cases fault : btiFault s
    · have result : (EodCases.eodW true p).run s = p.run s := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, Bool.false_eq_true]
      have kept := ordinary (.inr fault)
      exact ⟨fun branch => by have h := kept.1 branch; unfold KeepsBtt at *; rw [result]; exact h,
        result.symm ▸ kept.2⟩
    · obtain ⟨error, finish, out, notSee⟩ := (takenBtiEdge_iff s).1 taken feature fault
      have result : (EodCases.eodW true p).run s = .error (.User error) finish := by
        simp only [EodCases.eodW, ↓reduceIte, Prog.run_test, fault, EodCases.bteCall,
          Prog.run_call, Call.run, Exc.run, out]
      have kept := KAAuto.ArmFull.Functions.AArch64_BranchTargetException (pcBits s) s h0 a64
      exact ⟨keepsBtt_of_a64EL0OK (result.symm ▸ (out ▸ kept)), result.symm ▸ notSee⟩

private theorem regOffsetDecode_btt {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (valid : Bool) (sites : List Nat) (body : Prog)
        (step : StepReady s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (regDecode valid (featureAt s.regs .FEAT_BTI) sites body).run (loadDecodeState form [] s))
    (bti : TakenBtiEdge (regOffsetDecodeState form valid sites s))
    (ordinary : let after := regOffsetDecodeState form valid sites s
      valid = true → (featureAt after.regs .FEAT_BTI = false ∨ btiFault after = false) →
        KeepsBtt body.run after ∧ NoSee (body.run after)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  let entry := regOffsetDecodeState form valid sites s
  have regs : entry.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have feature : featureAt entry.regs .FEAT_BTI = featureAt s.regs .FEAT_BTI := by rw [regs]; rfl
  let selected := if valid then body else undefProg
  have exactRun : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      (EodCases.eodW (featureAt s.regs .FEAT_BTI) selected).run entry := by
    rw [dispatch]
    cases valid <;>
      simp only [regDecode, selected, entry, regOffsetDecodeState, loadDecodeState,
                 BtiStep.run_bumps,
        Bool.false_eq_true, ite_false, ite_true] <;> rfl
  have h0 : AtEL0 entry := by
    unfold AtEL0
    rw [regs]
    exact ⟨step.user.el0, step.btt⟩
  have a64 : entry.regs.PSTATE.nRW = 0#1 := by rw [regs]; exact step.user.aarch64
  have checked := eodProgram_keepsBtt _ selected entry feature bti h0 a64 (by
    intro guard
    cases valid with
    | false =>
      change KeepsBtt undefProg.run entry ∧ NoSee (undefProg.run entry)
      exact ⟨fun branch => branch, rfl⟩
    | true => exact ordinary rfl (by rwa [feature]))
  have clean : NoSee (__DecodeA64 (real := real) s.regs._PC.toNat word s) := exactRun.symm ▸
      checked.2
  have ran := (decodeExecute_eq_of_noSee word s step.off clean).trans exactRun
  intro branch
  rw [ran]
  exact checked.1 h0.2


open Forms.LoadStore.LdrReg in

theorem ldrReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4548, 4549, 4550] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4548, 4549, 4550] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4548, 4549, 4550] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrbReg in

theorem ldrbReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4551, 4552, 4553] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4551, 4552, 4553] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4551, 4552, 4553] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrhReg in

theorem ldrhReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4554, 4555, 4556] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) false x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4554, 4555, 4556] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4554, 4555, 4556] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrsbReg in

theorem ldrsbReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4557, 4558, 4559] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4557, 4558, 4559] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4557, 4558, 4559] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrshReg in

theorem ldrshReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4560, 4561, 4562] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4560, 4561, 4562] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4560, 4561, 4562] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.LdrswReg in

theorem ldrswReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        LoadReadReady x.Rn (dbytes (dsz x)) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (loadAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regLoadProg (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4563, 4564, 4565] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regLoadProg_noME (dsz x) (regsz x) true x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (by unfold dbytes dsz; first | decide | split <;> decide) (stack legal)
        (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4563, 4564, 4565] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4563, 4564, 4565] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrReg in

theorem strReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4569, 4570, 4571] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4569, 4570, 4571] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4569, 4570, 4571] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrbReg in

theorem strbReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4572, 4573, 4574] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)).2⟩

  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4572, 4573, 4574] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4572, 4573, 4574] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


open Forms.LoadStore.StrhReg in

theorem strhReg_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s)
    (stack : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      x.opt.getLsbD 1 = true → LoadStackEntry x.Rn (loadBaseState 4546 4547 (regOffsetState cut)))
    (memory : let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
      let decoded := regOffsetState cut
      x.opt.getLsbD 1 = true →
      (featureAt cut.regs .FEAT_BTI = false ∨ btiFault cut = false) →
        StoreWriteReady x.Rn x.Rt (dsz x) (regOffsetValue x.Rm (kind x.opt) (shiftOf x) cut)
          (loadBaseState 4546 4547 decoded) (storeAccess 4546 4547 true decoded))
    (bti : TakenBtiEdge (regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let body := regStoreProg (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
  refine regOffsetDecode_btt (form := form) (encode x) s (x.opt.getLsbD 1) [4575, 4576, 4577] body
      step
    (by simpa only [D, body, loadDecodeState, BtiStep.decodePrefix, Prog.run_setRegs,
                    BtiStep.run_bumps] using decode_eq (featureAt s.regs
                        .FEAT_BTI) real x s.regs._PC.toNat s ready rfl) bti ?_
  dsimp only
  intro legal ordinary
  refine ⟨?_, (regStoreProg_noME (dsz x) x.Rn x.Rt x.Rm (kind x.opt) (shiftOf x)
    (stack legal) (memory legal ordinary)).2⟩
  let cut := regOffsetDecodeState form (x.opt.getLsbD 1) [4575, 4576, 4577] s
  have cfg : MemReady cut := memReady_decode form.seeIndex
      (if x.opt.getLsbD 1 then [4575, 4576, 4577] else []) (memReady_of ready)
  have actual : execBody x cut = body.run cut := exec x cut cfg
  have source : BttKeep (execBody x) := by
    unfold execBody
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_register
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro branch
  rw [← actual]
  exact toKeeps source cut branch


end IsaWitness.Std.UserView.Decode
end
