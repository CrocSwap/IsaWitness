/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpEffects

/-!
# Scalar FP execution envelope (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpExecution

def accumulate (fmt : Format) (dst : Fin 32) (fpcr : BitVec 64) (mergeSource : Fin 32)
    (arithmetic : BitVec 64 → Effects (BitVec fmt.bits)) : Prog :=
  askMerging (fun _ => fpcr) fun merge =>
    let calculate := fun seed => .peek fpcrAt fun current =>
      (arithmetic current).lower (finish fmt dst seed)
    if merge then .peek (SimdReg.readV mergeSource 128) calculate
    else calculate (Zeros (n := 128))

def calculation {α : Type} (fmt : Format) (dst mergeSource : Fin 32) (operands : Regs → α)
    (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits)) : Prog :=
  checkFpen (.peek operands fun args =>
    .peek fpcrAt fun fpcr => accumulate fmt dst fpcr mergeSource (arithmetic args))

def accumulateModel (fmt : Format) (dst : Fin 32) (fpcr : BitVec 64) (mergeSource : Fin 32)
    (arithmetic : BitVec 64 → SailM (BitVec fmt.bits)) : SailM Unit := do
  let merge ← IsMerging fpcr
  let seed ← if merge then V_read mergeSource.val 128 else pure (Zeros (n := 128))
  let current ← FPCR_read ()
  let value ← arithmetic current
  let result ← Elem_set seed 0 fmt.bits value
  V_set dst.val 128 result

def calculationModel {α : Type} (fmt : Format) (dst mergeSource : Fin 32)
    (operands : Regs → α) (arithmetic : α → BitVec 64 → SailM (BitVec fmt.bits)) : SailM Unit := do
  CheckFPEnabled64 ()
  let s ← get
  accumulateModel fmt dst (fpcrAt s.regs) mergeSource (arithmetic (operands s.regs))

def binaryOperands (fmt : Format) (n m : Fin 32) (r : Regs) :
    BitVec fmt.bits × BitVec fmt.bits :=
  (SimdReg.readV n fmt.bits r, SimdReg.readV m fmt.bits r)

def fusedOperands (fmt : Format) (a n m : Fin 32) (r : Regs) :
    BitVec fmt.bits × BitVec fmt.bits × BitVec fmt.bits :=
  (SimdReg.readV a fmt.bits r, SimdReg.readV n fmt.bits r, SimdReg.readV m fmt.bits r)

theorem accumulate_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    (fmt : Format) (dst : Fin 32) (fpcr : BitVec 64) (mergeSource : Fin 32)
    (arithmetic : BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (accumulate fmt dst fpcr mergeSource arithmetic).run s =
      accumulateModel fmt dst fpcr mergeSource (fun ctrl => (arithmetic ctrl).sail) s := by
  let plan := mergePlan fpcr s.regs
  let t := BtiStep.bumpsState plan.2 s
  have tRegs : t.regs = s.regs := bumpsState_regs _ _
  have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [tRegs]
  have read : V_read mergeSource.val 128 t = .ok (SimdReg.readV mergeSource 128 t.regs) t :=
    readV_run mergeSource 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) t
  have modelMerge : IsMerging fpcr s = .ok plan.1 t := merging_run fpcr s ready
  have program (seed : BitVec 128) :
      ((arithmetic (fpcrAt t.regs)).lower (finish fmt dst seed)).run t =
        (do
          let value ← (arithmetic (fpcrAt t.regs)).sail
          let result ← Elem_set seed 0 fmt.bits value
          V_set dst.val 128 result : SailM Unit) t := by
    rw [Effects.lower_run _ _ t tReady]
    cases hv : (arithmetic (fpcrAt t.regs)).sail t with
    | error e u => simp only [Bind.bind, EStateM.bind, hv]
    | ok v u =>
      simp only [Bind.bind, EStateM.bind, hv]
      exact finish_run fmt dst seed v u (Effects.ready_of_sail_ok _ t tReady v u hv)
  rw [accumulate, askMerging_run, accumulateModel]
  rw [show mergePlan fpcr s.regs = plan from rfl]
  cases choice : plan.1 <;>
    simp only [choice, Bool.false_eq_true, ↓reduceIte, Prog.run, EStateM.bind,
      Bind.bind, modelMerge, fpcr_read_run, read, Pure.pure, EStateM.pure] <;>
    exact program _

theorem calculation_run
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
    [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
    [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
    {α : Type} (fmt : Format) (dst mergeSource : Fin 32) (operands : Regs → α)
    (arithmetic : α → BitVec 64 → Effects (BitVec fmt.bits))
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (calculation fmt dst mergeSource operands arithmetic).run s =
      calculationModel fmt dst mergeSource operands
        (fun args ctrl => (arithmetic args ctrl).sail) s := by
  rw [calculation, ← hSA.checkFpen_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok result t =>
    cases result
    have same := hSA.checkFPEnabled_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simpa only [Bind.bind, EStateM.bind, check, Prog.run, get, getThe, MonadStateOf.get,
      EStateM.get] using accumulate_run fmt dst (fpcrAt t.regs) mergeSource
        (arithmetic (operands t.regs)) t tReady

theorem accumulate_reuse_fpcr
    [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
    [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    (fmt : Format) (dst mergeSource : Fin 32)
    (arithmetic : BitVec 64 → SailM (BitVec fmt.bits)) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    accumulateModel fmt dst (fpcrAt s.regs) mergeSource arithmetic s =
      (do
        let merge ← IsMerging (fpcrAt s.regs)
        let seed ← if merge then V_read mergeSource.val 128 else pure (Zeros (n := 128))
        let value ← arithmetic (fpcrAt s.regs)
        let result ← Elem_set seed 0 fmt.bits value
        V_set dst.val 128 result : SailM Unit) s := by
  let plan := mergePlan (fpcrAt s.regs) s.regs
  let t := BtiStep.bumpsState plan.2 s
  have read : V_read mergeSource.val 128 t = .ok (SimdReg.readV mergeSource 128 t.regs) t :=
    readV_run mergeSource 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) t
  have merge : IsMerging (fpcrAt s.regs) s = .ok plan.1 t := merging_run _ s ready
  have sameRegs : t.regs = s.regs := bumpsState_regs _ _
  cases choice : plan.1 <;> simp only [accumulateModel, Bind.bind, EStateM.bind, merge, choice,
    Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, read, fpcr_read_run, sameRegs]

end IsaWitness.ModelIface.Decode.FormsStep.FpExecution
