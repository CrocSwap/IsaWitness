/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdShiftRetry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.Retry
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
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
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! EL0 preservation (`A64EL0OK`, `KeepsBtt`, `ResultOK`) and SEE-retry characterization for the
5 SIMD shift release roots (`shl`, `shrn`, `sshll`, `ushll`, `ushr`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure
open IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorPermute
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg
    IsaWitness.Std.VectorEnable

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem decodedShift_btt {F real : Type} [SailReal real] {f : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {exec : BtiStep.ExecSpec F}
    (dispatch : RangedBtiStep.DecodeEq encode model f []) (eq : ReadyBtiStep.ExecEq model exec)
    (x : F) (s : State) (ready : UserReady f s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set f.seeIndex s.regs}))
    (ordinary : ∀ t, ReadyBtiStep.ExecutionConfig t.regs → AdvSimdAccessEdge t →
      NoME (exec.prog x).run t ∧ NoSee ((exec.prog x).run t))
    (kept : A64EL0OK ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set f.seeIndex s.regs}
  have config := ReadyBtiStep.preparedConfig ready f.seeIndex []
  have good := ordinary after config access
  have same := eq x after config
  have safe : NoSee (model x after) := by rw [same]; exact good.2
  have branch := dispatch real x s.regs._PC.toNat s ready
  have noSee : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rcases decodeA64_bti_outcome_at (sites := []) x s ready branch with ⟨guard, out⟩ |
        ⟨bti, fault, out⟩
    · rw [out]
      exact safe
    · obtain ⟨error, finish, took, noRetry⟩ := (takenBtiEdge_iff after).1 taken bti fault
      rw [out]
      change NoSee (EStateM.bind (AArch64_BranchTargetException (pcBits after)) (fun _ => model x)
                    after)
      rw [EStateM.bind, took]
      exact noRetry
  apply keepsBtt_of_a64EL0OK
  rw [decodeExecute_eq_of_noSee (encode x) s off noSee]
  exact kept

theorem shlVector_btt {real : Type} [SailReal real] (x : ShlVector.Fields) (s : State)
    (ready : UserReady ShlVector.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set ShlVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set ShlVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (ShlVector.encode x)) s := by
  refine decodedShift_btt ShlVector.decode_eq ShlVector.exec_eq x s ready off access taken ?_
    (shlVector_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [ShlVector.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t config checked


theorem shrn_btt {real : Type} [SailReal real] (x : Shrn.Fields) (s : State)
    (ready : UserReady Shrn.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Shrn.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Shrn.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Shrn.encode x)) s := by
  refine decodedShift_btt Shrn.decode_eq Shrn.exec_eq x s ready off access taken ?_
    (shrn_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [Shrn.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t config checked


theorem sshll_btt {real : Type} [SailReal real] (x : Sshll.Fields) (s : State)
    (ready : UserReady Sshll.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Sshll.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Sshll.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Sshll.encode x)) s := by
  refine decodedShift_btt Sshll.decode_eq Sshll.exec_eq x s ready off access taken ?_
    (sshll_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [Sshll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t config checked


theorem ushll_btt {real : Type} [SailReal real] (x : Ushll.Fields) (s : State)
    (ready : UserReady Ushll.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushll.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ushll.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ushll.encode x)) s := by
  refine decodedShift_btt Ushll.decode_eq Ushll.exec_eq x s ready off access taken ?_
    (ushll_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [Ushll.exec, PairSpec.exec]
  split
  · exact undefinedProgram_noME t
  · exact vectorProgram_noME _ _ _ t config checked


theorem ushrScalar_btt {real : Type} [SailReal real] (x : UshrScalar.Fields) (s : State)
    (ready : UserReady UshrScalar.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrScalar.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrScalar.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (UshrScalar.encode x)) s := by
  refine decodedShift_btt UshrScalar.decode_eq UshrScalar.exec_eq x s ready off access taken ?_
    (ushrScalar_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [UshrScalar.exec]
  split
  · exact vectorProgram_noME _ _ _ t config checked
  · exact undefinedProgram_noME t


theorem ushrVector_btt {real : Type} [SailReal real] (x : UshrVector.Fields) (s : State)
    (ready : UserReady UshrVector.form s) (step : StepReady s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrVector.form.seeIndex s.regs}))
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set UshrVector.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (UshrVector.encode x)) s := by
  refine decodedShift_btt UshrVector.decode_eq UshrVector.exec_eq x s ready off access taken ?_
    (ushrVector_decodeA64_a64EL0 x s ready step)
  intro t config checked
  simp only [UshrVector.exec]
  split
  · exact vectorProgram_noME _ _ _ t config checked
  · exact undefinedProgram_noME t


end IsaWitness.Std.UserView.Decode
end
