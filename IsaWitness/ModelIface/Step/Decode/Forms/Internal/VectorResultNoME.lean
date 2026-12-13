/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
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
public import IsaWitness.ModelIface.Step.Kit.FieldReadyBtiStep
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg
    IsaWitness.Std.VectorEnable
open IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- An exact access-check outcome that can be carried into decode-execute. -/
def AdvSimdAccessEdge (s : State) : Prop :=
  NoME (AArch64_CheckFPAdvSIMDEnabled ()) s ∧ NoSee (AArch64_CheckFPAdvSIMDEnabled () s)

theorem advSimdAccessEdge_iff (s : State) : AdvSimdAccessEdge s ↔
    (NoME (AArch64_CheckFPAdvSIMDEnabled ()) s ∧ NoSee (AArch64_CheckFPAdvSIMDEnabled () s)) :=
  Iff.rfl

private theorem vectorStore_returns {n : Nat} (dst : Fin 32) (value : Regs → BitVec n)
    (length : Regs → Int) (s : State) :
    ∃ t, (storeWith dst (fun u => value u.regs) length).run s = .ok () t := by
  obtain ⟨pick, actual⟩ := undef_pure .bool trivial (nextLabel 514 s) (bumpState 514 s)
  simp only [storeWith, Prog.run_choose, actual]
  exact ⟨_, rfl⟩

theorem vectorWriter_returns {n : Nat} (dst : Fin 32) (value : Regs → BitVec n) (s : State) :
    ∃ t, (writeV dst value).run s = .ok () t := by
  simp only [writeV, testRegs, Prog.run_test]
  split <;> rw [lengthSetup_run, askEnabled_run] <;> exact vectorStore_returns _ _ _ _

theorem vectorProgram_noME {n : Nat} (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec n) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : AdvSimdAccessEdge s) :
    NoME ((VectorResult.prog sites dst value).run) s ∧
      NoSee ((VectorResult.prog sites dst value).run s) := by
  have exactRun := checkAdvSimd_run (BtiStep.bumps sites (writeV dst value)) s
    cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have accessChecked := (advSimdAccessEdge_iff s).1 access
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
      have err : (VectorResult.prog sites dst value).run s = .error e t := by
        rw [VectorResult.prog, ← exactRun]
        simp only [EStateM.bind, checked]
      refine ⟨noME_iff.2 ?_, ?_⟩
      · intro e' t' result
        exact noME_iff.1 accessChecked.1 e' t' (checked.trans (err.symm.trans result))
      · rw [err, ← checked]
        exact accessChecked.2
  | ok ok t =>
      obtain ⟨u, written⟩ := vectorWriter_returns dst value (BtiStep.bumpsState sites t)
      have result : (VectorResult.prog sites dst value).run s = .ok () u := by
        rw [VectorResult.prog, ← exactRun]
        simp only [EStateM.bind, checked, BtiStep.run_bumps]
        exact written
      exact ⟨noME_of_ok result, by rw [result]; trivial⟩


/-- A reserved vector operand may raise the modelled Undefined without requesting SEE. -/
theorem undefinedProgram_noME (s : State) :
    NoME ((Prog.raise (fun _ => .Error_Undefined ())).run) s ∧
      NoSee ((Prog.raise (fun _ => .Error_Undefined ())).run s) := by
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro e t outcome
    simp only [Prog.run_raise] at outcome
    cases outcome
    exact ⟨_, rfl⟩
  · simp only [Prog.run_raise]
    rfl

/-- The result-side SIMD equation carries an access exception unchanged, or
performs a vector write that returns with the exact Sail choice label. -/
theorem vectorResult_noME {n : Nat} {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec n}
    (width : Width n) (equation : VectorResult.ResultEquation model sites dst value)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : AdvSimdAccessEdge s) :
    NoME model s ∧ NoSee (model s) := by
  have same := VectorResult.result_run width equation s cfg
  have checked := vectorProgram_noME sites dst value s cfg access
  refine ⟨noME_iff.2 ?_, by rw [same]; exact checked.2⟩
  intro error final failed
  exact noME_iff.1 checked.1 error final (same.symm.trans failed)

/-- The field-indexed decode prefix supplies the exact state for the common
access check and the BTI edge. -/
theorem decodedVector_noME {F real : Type} [SailReal real] {f : Form} {n : Nat}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {executeSites : List Nat} {dst : Fin 32} {value : Regs → BitVec n}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites) (x : F) (s : State)
    (ready : UserReady f s) (off : Debug.Off s)
    (width : Width n) (equation : VectorResult.ResultEquation (model x) executeSites dst value)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  exact noME_a64_bti_at x s ready off (dispatch real x s.regs._PC.toNat s ready)
    (vectorResult_noME width equation _ (ReadyBtiStep.preparedConfig ready _ _) access)
    ((takenBtiEdge_iff _).1 taken)

/-- Apply the shared decoder proof to the form's existing execute program. -/
theorem decodedAdvSimdProgram_noME {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {decodeSites : F → List Nat}
    {exec : BtiStep.ExecSpec F}
    (dispatch : FieldReadyBtiStep.DecodeEq encode model f decodeSites)
    (equation : ReadyBtiStep.ExecEq model exec) (x : F) (s : State)
    (ready : UserReady f s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState (decodeSites x) {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (ordinary : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → AdvSimdAccessEdge t →
      NoME (exec.prog x).run t ∧ NoSee ((exec.prog x).run t)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at x s ready off (dispatch real x s.regs._PC.toNat s ready)
    ?_ ((takenBtiEdge_iff _).1 taken)
  let after := BtiStep.bumpsState (decodeSites x)
      {s with regs := Register.SEE.set f.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig after.regs := ReadyBtiStep.preparedConfig ready _ _
  have result := ordinary after cfg access
  have same := equation x after cfg
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro e t error
    exact noME_iff.1 result.1 e t (same.symm.trans error)
  · change NoSee (model x after)
    rw [same]
    exact result.2

end IsaWitness.Std.UserView.Decode
end
