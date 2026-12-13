/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorArithmeticNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorArithmeticNoME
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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorLogicalNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorLogicalNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorPermuteNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorPermuteNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorTransferNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorTransferNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.GprResult.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! EL0 branch-state preservation for vector arithmetic, transfer, permutation and logical decoders.
    -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg
    IsaWitness.Std.VectorEnable
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorPermute
    IsaWitness.Std.Forms.VectorTransfer
open IsaWitness.Std.Forms.VectorLogical

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem vectorProgram_controls {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec n) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : AdvSimdAccessEdge s) (el0 : AtEL0 s) (nrw : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK ((VectorResult.prog sites dst value).run s) ∧
      NoSee ((VectorResult.prog sites dst value).run s) :=
  ⟨vectorProgram_a64EL0 sites dst value s cfg el0 nrw,
   (vectorProgram_noME sites dst value s cfg access).2⟩

private theorem undefinedProgram_controls (s : State) (el0 : AtEL0 s) :
    A64EL0OK ((Prog.raise (fun _ => .Error_Undefined ())).run s) ∧
      NoSee ((Prog.raise (fun _ => .Error_Undefined ())).run s) :=
  ⟨⟨Or.inl el0.1, el0.2⟩, (undefinedProgram_noME s).2⟩

private theorem decodedAdvSimdProgram_btt {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {exec : BtiStep.ExecSpec F}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites)
    (equation : ReadyBtiStep.ExecEq model exec) (x : F) (s : State)
    (ready : UserReady f s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (ordinary : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → AdvSimdAccessEdge t →
      AtEL0 t → t.regs.PSTATE.nRW = 0#1 →
      A64EL0OK ((exec.prog x).run t) ∧ NoSee ((exec.prog x).run t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_decodedProgram (body := model) x s ready step
    (dispatch real x s.regs._PC.toNat s ready) taken ?_
  let after := BtiStep.bumpsState (decodeSites x)
      {s with regs := Register.SEE.set f.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have stable : after.regs = Register.SEE.set f.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have h0 : AtEL0 after := by
    unfold AtEL0
    rw [stable]
    exact ⟨step.user.el0, step.btt⟩
  have h64 : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact step.user.aarch64
  change A64EL0OK (model x after) ∧ NoSee (model x after)
  rw [equation x after cfg]
  exact ordinary after cfg access h0 h64

private theorem vectorResult_controls {n : Nat} {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec n}
    (width : Width n) (equation : VectorResult.ResultEquation model sites dst value)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : AdvSimdAccessEdge s)
    (el0 : AtEL0 s) (nrw : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (model s) ∧ NoSee (model s) := by
  rw [VectorResult.result_run width equation s cfg]
  exact vectorProgram_controls sites dst value s cfg access el0 nrw

private theorem decodedVector_btt {F real : Type} [SailReal real] {f : Form} {n : Nat}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {executeSites : List Nat} {dst : Fin 32} {value : Regs → BitVec n}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites) (x : F) (s : State)
    (ready : UserReady f s) (step : StepReady s)
    (width : Width n) (equation : VectorResult.ResultEquation (model x) executeSites dst value)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_decodedProgram (body := model) x s ready step
    (dispatch real x s.regs._PC.toNat s ready) taken ?_
  let after := BtiStep.bumpsState (decodeSites x)
      {s with regs := Register.SEE.set f.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have stable : after.regs = Register.SEE.set f.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have h0 : AtEL0 after := by
    unfold AtEL0
    rw [stable]
    exact ⟨step.user.el0, step.btt⟩
  have h64 : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact step.user.aarch64
  exact vectorResult_controls width equation after cfg access h0 h64

theorem addVector_btt {real : Type} [SailReal real] (x : AddVector.Fields) (s : State)
    (ready : UserReady AddVector.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (AddVector.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    AddVector.decode_eq AddVector.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [AddVector.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem addv_btt {real : Type} [SailReal real] (x : Addv.Fields) (s : State)
    (ready : UserReady Addv.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Addv.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Addv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Addv.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Addv.decode_eq Addv.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Addv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmeqReg_btt {real : Type} [SailReal real] (x : CmeqReg.Fields) (s : State)
    (ready : UserReady CmeqReg.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmeqReg.decodeSites x) {s with regs := Register.SEE.set CmeqReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmeqReg.decodeSites x) {s with regs := Register.SEE.set CmeqReg.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CmeqReg.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := CmeqReg.decodeSites)
    CmeqReg.decode_eq CmeqReg.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [CmeqReg.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmeqZero_btt {real : Type} [SailReal real] (x : CmeqZero.Fields) (s : State)
    (ready : UserReady CmeqZero.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmeqZero.decodeSites x) {s with regs := Register.SEE.set CmeqZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmeqZero.decodeSites x) {s with regs := Register.SEE.set CmeqZero.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CmeqZero.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := CmeqZero.decodeSites)
    CmeqZero.decode_eq CmeqZero.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [CmeqZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmgeZero_btt {real : Type} [SailReal real] (x : CmgeZero.Fields) (s : State)
    (ready : UserReady CmgeZero.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmgeZero.decodeSites x) {s with regs := Register.SEE.set CmgeZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmgeZero.decodeSites x) {s with regs := Register.SEE.set CmgeZero.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CmgeZero.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := CmgeZero.decodeSites)
    CmgeZero.decode_eq CmgeZero.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [CmgeZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmhi_btt {real : Type} [SailReal real] (x : Cmhi.Fields) (s : State)
    (ready : UserReady Cmhi.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (Cmhi.decodeSites x) {s with regs := Register.SEE.set Cmhi.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (Cmhi.decodeSites x) {s with regs := Register.SEE.set Cmhi.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Cmhi.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := Cmhi.decodeSites)
    Cmhi.decode_eq Cmhi.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Cmhi.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmltZero_btt {real : Type} [SailReal real] (x : CmltZero.Fields) (s : State)
    (ready : UserReady CmltZero.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmltZero.decodeSites x) {s with regs := Register.SEE.set CmltZero.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmltZero.decodeSites x) {s with regs := Register.SEE.set CmltZero.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CmltZero.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := CmltZero.decodeSites)
    CmltZero.decode_eq CmltZero.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [CmltZero.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cnt_btt {real : Type} [SailReal real] (x : Cnt.Fields) (s : State)
    (ready : UserReady Cnt.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Cnt.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Cnt.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Cnt.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Cnt.decode_eq Cnt.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Cnt.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem umaxp_btt {real : Type} [SailReal real] (x : Umaxp.Fields) (s : State)
    (ready : UserReady Umaxp.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxp.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Umaxp.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Umaxp.decode_eq Umaxp.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Umaxp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem xtn_btt {real : Type} [SailReal real] (x : Xtn.Fields) (s : State)
    (ready : UserReady Xtn.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Xtn.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Xtn.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Xtn.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Xtn.decode_eq Xtn.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Xtn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem addpScalar_btt {real : Type} [SailReal real] (x : AddpScalar.Fields) (s : State)
    (ready : UserReady AddpScalar.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpScalar.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (AddpScalar.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    AddpScalar.decode_eq AddpScalar.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [AddpScalar.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem addpVector_btt {real : Type} [SailReal real] (x : AddpVector.Fields) (s : State)
    (ready : UserReady AddpVector.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set AddpVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (AddpVector.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    AddpVector.decode_eq AddpVector.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [AddpVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem cmgeZeroScalar_btt {real : Type} [SailReal real] (x : CmgeZeroScalar.Fields) (s : State)
    (ready : UserReady CmgeZeroScalar.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (CmgeZeroScalar.decodeSites x) {s with regs := Register.SEE.set CmgeZeroScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (CmgeZeroScalar.decodeSites x) {s with regs := Register.SEE.set CmgeZeroScalar.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (CmgeZeroScalar.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := CmgeZeroScalar.decodeSites)
    CmgeZeroScalar.decode_eq CmgeZeroScalar.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [CmgeZeroScalar.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem cmhs_btt {real : Type} [SailReal real] (x : Cmhs.Fields) (s : State)
    (ready : UserReady Cmhs.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (Cmhs.decodeSites x) {s with regs := Register.SEE.set Cmhs.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (Cmhs.decodeSites x) {s with regs := Register.SEE.set Cmhs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Cmhs.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := Cmhs.decodeSites)
    Cmhs.decode_eq Cmhs.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Cmhs.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem rev32_btt {real : Type} [SailReal real] (x : Rev32.Fields) (s : State)
    (ready : UserReady Rev32.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev32.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev32.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Rev32.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Rev32.decode_eq Rev32.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Rev32.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem rev64_btt {real : Type} [SailReal real] (x : Rev64.Fields) (s : State)
    (ready : UserReady Rev64.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev64.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Rev64.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Rev64.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Rev64.decode_eq Rev64.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Rev64.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem saddl_btt {real : Type} [SailReal real] (x : Saddl.Fields) (s : State)
    (ready : UserReady Saddl.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Saddl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Saddl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Saddl.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Saddl.decode_eq Saddl.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Saddl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem subVector_btt {real : Type} [SailReal real] (x : SubVector.Fields) (s : State)
    (ready : UserReady SubVector.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set SubVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set SubVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (SubVector.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    SubVector.decode_eq SubVector.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [SubVector.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem uadalp_btt {real : Type} [SailReal real] (x : Uadalp.Fields) (s : State)
    (ready : UserReady Uadalp.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uadalp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uadalp.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Uadalp.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Uadalp.decode_eq Uadalp.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Uadalp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem uaddlp_btt {real : Type} [SailReal real] (x : Uaddlp.Fields) (s : State)
    (ready : UserReady Uaddlp.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddlp.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddlp.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Uaddlp.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Uaddlp.decode_eq Uaddlp.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Uaddlp.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem uaddw_btt {real : Type} [SailReal real] (x : Uaddw.Fields) (s : State)
    (ready : UserReady Uaddw.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddw.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uaddw.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Uaddw.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Uaddw.decode_eq Uaddw.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Uaddw.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem umaxv_btt {real : Type} [SailReal real] (x : Umaxv.Fields) (s : State)
    (ready : UserReady Umaxv.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxv.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Umaxv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Umaxv.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Umaxv.decode_eq Umaxv.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Umaxv.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem ushl_btt {real : Type} [SailReal real] (x : Ushl.Fields) (s : State)
    (ready : UserReady Ushl.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ushl.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Ushl.decode_eq Ushl.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Ushl.exec, PairSpec.exec]
  split
  · exact undefinedProgram_controls t el0
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw


theorem andVector_btt {real : Type} [SailReal real] (x : And.Fields) (s : State)
    (ready : UserReady And.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set And.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set And.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (And.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => []) And.decode_eq x s ready step
    (dataSize_legal (And.wide x))
        (maskModel_run .and false (And.wide x) (And.dst x) (And.srcN x) (And.srcM x)) access taken


theorem bicRegVector_btt {real : Type} [SailReal real] (x : BicReg.Fields) (s : State)
    (ready : UserReady BicReg.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BicReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BicReg.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BicReg.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => []) BicReg.decode_eq x s ready step
    (dataSize_legal (BicReg.wide x))
        (maskModel_run .and true (BicReg.wide x) (BicReg.dst x) (BicReg.srcN x) (BicReg.srcM x))
            access taken


theorem orrRegVector_btt {real : Type} [SailReal real] (x : OrrReg.Fields) (s : State)
    (ready : UserReady OrrReg.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set OrrReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set OrrReg.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (OrrReg.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => []) OrrReg.decode_eq x s ready step
    (dataSize_legal (OrrReg.wide x))
        (maskModel_run .or false (OrrReg.wide x) (OrrReg.dst x) (OrrReg.srcN x) (OrrReg.srcM x))
            access taken


theorem bifVector_btt {real : Type} [SailReal real] (x : Bif.Fields) (s : State)
    (ready : UserReady Bif.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4000] {s with regs := Register.SEE.set Bif.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4000] {s with regs := Register.SEE.set Bif.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Bif.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => [4000]) Bif.decode_eq x s ready step
    (dataSize_legal (Bif.wide x))
        (bitModel_run .VBitOp_VBIF (Bif.wide x) (Bif.dst x) (Bif.srcN x) (Bif.srcM x)) access taken


theorem bitVector_btt {real : Type} [SailReal real] (x : Bit.Fields) (s : State)
    (ready : UserReady Bit.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4001] {s with regs := Register.SEE.set Bit.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4001] {s with regs := Register.SEE.set Bit.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Bit.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => [4001]) Bit.decode_eq x s ready step
    (dataSize_legal (Bit.wide x))
        (bitModel_run .VBitOp_VBIT (Bit.wide x) (Bit.dst x) (Bit.srcN x) (Bit.srcM x)) access taken


theorem bslVector_btt {real : Type} [SailReal real] (x : Bsl.Fields) (s : State)
    (ready : UserReady Bsl.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4002] {s with regs := Register.SEE.set Bsl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4002] {s with regs := Register.SEE.set Bsl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Bsl.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => [4002]) Bsl.decode_eq x s ready step
    (dataSize_legal (Bsl.wide x))
        (bitModel_run .VBitOp_VBSL (Bsl.wide x) (Bsl.dst x) (Bsl.srcN x) (Bsl.srcM x)) access taken


theorem eorVector_btt {real : Type} [SailReal real] (x : Eor.Fields) (s : State)
    (ready : UserReady Eor.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4003] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4003] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Eor.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => [4003]) Eor.decode_eq x s ready step
    (dataSize_legal (Eor.wide x))
        (bitModel_run .VBitOp_VEOR (Eor.wide x) (Eor.dst x) (Eor.srcN x) (Eor.srcM x)) access taken


theorem notVector_btt {real : Type} [SailReal real] (x : Not.Fields) (s : State)
    (ready : UserReady Not.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Not.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Not.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Not.encode x)) s :=
  decodedVector_btt (decodeSites := fun _ => []) Not.decode_eq x s ready step
    (dataSize_legal (Not.wide x)) (Not.model_run x) access taken


theorem uzp1_btt {real : Type} [SailReal real] (x : Uzp1.Fields) (s : State)
    (ready : UserReady Uzp1.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uzp1.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Uzp1.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Uzp1.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Uzp1.decode_eq Uzp1.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Uzp1.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem ext_btt {real : Type} [SailReal real] (x : Ext.Fields) (s : State)
    (ready : UserReady Ext.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ext.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ext.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ext.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Ext.decode_eq Ext.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Ext.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem zip1_btt {real : Type} [SailReal real] (x : Zip1.Fields) (s : State)
    (ready : UserReady Zip1.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Zip1.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Zip1.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Zip1.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Zip1.decode_eq Zip1.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Zip1.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem dupScalar_btt {real : Type} [SailReal real] (x : DupScalar.Fields) (s : State)
    (ready : UserReady DupScalar.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupScalar.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (DupScalar.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    DupScalar.decode_eq DupScalar.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [DupScalar.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem dupGeneral_btt {real : Type} [SailReal real] (x : DupGeneral.Fields) (s : State)
    (ready : UserReady DupGeneral.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupGeneral.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupGeneral.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (DupGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    DupGeneral.decode_eq DupGeneral.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [DupGeneral.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem insVector_btt {real : Type} [SailReal real] (x : InsVector.Fields) (s : State)
    (ready : UserReady InsVector.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (InsVector.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    InsVector.decode_eq InsVector.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [InsVector.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem insGeneral_btt {real : Type} [SailReal real] (x : InsGeneral.Fields) (s : State)
    (ready : UserReady InsGeneral.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsGeneral.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set InsGeneral.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (InsGeneral.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    InsGeneral.decode_eq InsGeneral.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [InsGeneral.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem dupVector_btt {real : Type} [SailReal real] (x : DupVector.Fields) (s : State)
    (ready : UserReady DupVector.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set DupVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (DupVector.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    DupVector.decode_eq DupVector.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [DupVector.exec]
  split
  · exact vectorProgram_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0


theorem tbl_btt {real : Type} [SailReal real] (x : Tbl.Fields) (s : State)
    (ready : UserReady Tbl.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Tbl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Tbl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Tbl.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Tbl.decode_eq Tbl.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  exact vectorProgram_controls _ _ _ t cfg checked el0 nrw



open LocAlg in
private theorem moveProg_controls (lane : Nat) (dst : BitVec 5) (value : Regs → BitVec 64)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs) (access : AdvSimdAccessEdge s)
    (el0 : AtEL0 s) (nrw : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (moveProg lane dst value |>.run s) ∧ NoSee (moveProg lane dst value |>.run s) := by
  refine ⟨?_, (moveProg_noME lane dst value s cfg access).2⟩
  let result := GprResult.prog [] dst value
  have frame : KeepsA64EL0 result.run := by
    intro t h0 h64
    have closed : DecoderProgram result := by
      simp only [result, GprResult.prog, BtiStep.bumps, List.foldr_nil]
      refine .setRegs ?_ .done
      unfold PreservesDecodeControls GprResult.footprint
      by_cases slot : dst.toNat < 31 <;> simp [slot, overlap]
    exact (closed.run t h0 h64).1
  by_cases zero : lane = 0
  · have receipt : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using
        (checkFpen_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
    rw [receipt]
    exact ka_bind (KAAuto.ArmFull.Functions.AArch64_CheckFPEnabled ()) (fun _ => frame) s el0 nrw
  · have receipt : (moveProg lane dst value).run s =
        EStateM.bind (AArch64_CheckFPAdvSIMDEnabled ()) (fun _ => result.run) s := by
      simpa only [moveProg, zero, ↓reduceIte] using
        (checkAdvSimd_run result s cfg.el0 cfg.noAArch32Above cfg.aa64el0).symm
    rw [receipt]
    exact ka_bind (KAAuto.ArmFull.Functions.AArch64_CheckFPAdvSIMDEnabled ()) (fun _ => frame) s el0
        nrw

theorem umov_btt {real : Type} [SailReal real] (x : Umov.Fields) (s : State)
    (ready : UserReady Umov.form s) (step : StepReady s)
    (access : AdvSimdAccessEdge {s with regs := Register.SEE.set Umov.form.seeIndex s.regs})
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Umov.form.seeIndex s.regs}) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Umov.encode x)) s := by
  apply decodedAdvSimdProgram_btt (decodeSites := fun _ => [])
    Umov.decode_eq Umov.exec_eq x s ready step access taken
  intro t cfg checked el0 nrw
  simp only [Umov.exec]
  split
  · exact moveProg_controls _ _ _ t cfg checked el0 nrw
  · exact undefinedProgram_controls t el0



private theorem immediateVector_controls (dst : Fin 32) (op q : BitVec 1) (cmode : BitVec 4)
    (byte : BitVec 8) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : (Imm.selectOp cmode op q).isSome = true → AdvSimdAccessEdge s)
    (el0 : AtEL0 s) (nrw : s.regs.PSTATE.nRW = 0#1) :
    A64EL0OK (Imm.decodedBody dst op q cmode byte s) ∧
      NoSee (Imm.decodedBody dst op q cmode byte s) := by
  cases selected : Imm.selectOp cmode op q with
  | none =>
    have raised : Imm.decodedBody dst op q cmode byte s = .error (.User (.Error_Undefined ())) s :=
      by
      simp only [Imm.decodedBody, selected]
      rfl
    rw [raised]
    exact ⟨⟨Or.inl el0.1, el0.2⟩, rfl⟩
  | some kind =>
    have checked := vectorResult_controls (dataSize_legal (q == 1#1))
      (Imm.execute_run kind (q == 1#1) (expanded op cmode byte) dst) s cfg
      (access (by simp [selected])) el0 nrw
    simpa only [Imm.decodedBody, selected] using checked

theorem movi_btt {real : Type} [SailReal real] (x : Movi.Fields) (s : State)
    (ready : UserReady Movi.form s) (step : StepReady s)
    (access : (Movi.option x).isSome = true →
      AdvSimdAccessEdge
          (BtiStep.bumpsState (Movi.preSites x) {s with regs := Register.SEE.set Movi.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState (Movi.preSites x) {s with regs := Register.SEE.set Movi.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Movi.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (Movi.decode_eq real x s.regs._PC.toNat s ready) taken
      ?_
  let after := BtiStep.bumpsState (Movi.preSites x)
      {s with regs := Register.SEE.set Movi.form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set Movi.form.seeIndex s.regs :=
    BtiStep.bumpsState_regs _ _
  have h0 : AtEL0 after := by
    unfold AtEL0
    rw [stable]
    exact ⟨step.user.el0, step.btt⟩
  have h64 : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact step.user.aarch64
  exact immediateVector_controls (Movi.dst x) (Movi.op x) x.q (Movi.cmode x)
    (Movi.byte x) after (ReadyBtiStep.preparedConfig ready _ _) access h0 h64


theorem bicImmVector_btt {real : Type} [SailReal real] (x : BicImm.Fields) (s : State)
    (ready : UserReady BicImm.form s) (step : StepReady s)
    (access : (BicImm.option x).isSome = true →
      AdvSimdAccessEdge
          (BtiStep.bumpsState (BicImm.preSites x) {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState (BicImm.preSites x) {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (BicImm.encode x)) s := by
  refine btt_of_decodedProgram x s ready step (BicImm.decode_eq real x s.regs._PC.toNat s ready)
      taken ?_
  let after := BtiStep.bumpsState (BicImm.preSites x)
      {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set BicImm.form.seeIndex s.regs :=
    BtiStep.bumpsState_regs _ _
  have h0 : AtEL0 after := by
    unfold AtEL0
    rw [stable]
    exact ⟨step.user.el0, step.btt⟩
  have h64 : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact step.user.aarch64
  exact immediateVector_controls (BicImm.dst x) (BicImm.op x) x.q (BicImm.cmode x)
    (BicImm.byte x) after (ReadyBtiStep.preparedConfig ready _ _) access h0 h64



end IsaWitness.Std.UserView.Decode
end
