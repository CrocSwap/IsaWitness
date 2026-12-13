/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.VectorResult.Defs
import IsaWitness.ModelIface.Core.P.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.P.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.P.Kit.SimdVectorStore

public noncomputable section

-- CORE: A SIMD result runs after the common access gates and consumes its fixed computation draws.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.VectorResult

theorem reads_z (i : Fin 32) : Loc.z i ∈ reads := by
  simp [reads]

theorem result_run {n : Nat} (legal : SimdReg.Width n) {model : SailM Unit} {sites : List Nat}
    {dst : Fin 32} {value : Regs → BitVec n} (equation : ResultEquation model sites dst value) (s :
        State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model s = (prog sites dst value).run s := by
  rw [equation s, prog, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  cases hx : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [EStateM.bind, hx]
  | ok v t =>
    cases v
    have hr := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 hx
    let out := BtiStep.bumpsState sites t
    have ho : out.regs = t.regs := BtiStep.bumpsState_regs _ _
    have cfg : ReadyBtiStep.ExecutionConfig out.regs := by rwa [ho, hr]
    simp only [EStateM.bind, hx, BtiStep.run_bumps]
    have h := SimdReg.writeV_run dst legal value out cfg
    rwa [ho] at h

@[expose]
def sizedExecSpecWith {F : Type} {n : F → Nat} (sites : F → List Nat) (dst : F → Fin 32)
    (value : (x : F) → Regs → BitVec (n x)) (locations : List Loc)
    (covers : ∀ l ∈ reads, l ∈ locations)
    (hv : ∀ x, ReadsRegs locations (value x)) : BtiStep.ExecSpec F where
  prog x := prog (sites x) (dst x) (value x)
  reads := locations
  bti_reads l hl := covers l (by simp [reads, hl])
  prog_reads x := by
    unfold prog
    apply checkAdvSimd_reads (by intro l hl; exact covers l (by simp [reads, hl]))
    apply BtiStep.bumps_reads
    apply SimdReg.writeV_reads
    · intro l hl; exact covers l (by simp [reads, hl])
    · intro l hl; exact covers l (by simp [reads, hl])
    · intro l hl; exact covers l (by simp [reads, hl])
    · exact covers _ (reads_z _)
    · exact hv _

@[expose]
def sizedExecSpec {F : Type} {n : F → Nat} (sites : F → List Nat) (dst : F → Fin 32)
    (value : (x : F) → Regs → BitVec (n x)) (hv : ∀ x, ReadsRegs reads (value x)) :
    BtiStep.ExecSpec F where
  prog x := prog (sites x) (dst x) (value x)
  reads := reads
  bti_reads l hl := by simp [reads, hl]
  prog_reads x := by
    unfold prog
    apply checkAdvSimd_reads (by intro l hl; simp [reads, hl])
    apply BtiStep.bumps_reads
    apply SimdReg.writeV_reads
    · intro l hl; simp [reads, hl]
    · intro l hl; simp [reads, hl]
    · intro l hl; simp [reads, hl]
    · exact reads_z _
    · exact hv _

@[expose]
def execSpec {F : Type} {n : Nat} (sites : F → List Nat) (dst : F → Fin 32) (value : F → Regs →
    BitVec n)
    (hv : ∀ x, ReadsRegs reads (value x)) : BtiStep.ExecSpec F :=
  sizedExecSpec sites dst value hv

theorem sizedExecEq {F : Type} {n : F → Nat}
    {model : F → SailM Unit} {sites : F → List Nat} {dst : F → Fin 32}
    {value : (x : F) → Regs → BitVec (n x)}
    (legal : ∀ x, SimdReg.Width (n x)) (hv : ∀ x, ReadsRegs reads (value x))
    (hm : ∀ x, ResultEquation (model x) (sites x) (dst x) (value x)) :
    ReadyBtiStep.ExecEq model (sizedExecSpec sites dst value hv) := by
  intro x s ready
  exact result_run (legal x) (hm x) s ready

theorem featureExecEq {F : Type} {n : Nat} (feature : Feature) (legal : SimdReg.Width n)
    {model : F → SailM Unit} {sites : F → List Nat} {dst : F → Fin 32} {value : F → Regs → BitVec n}
    (hv : ∀ x, ReadsRegs reads (value x))
    (hm : ∀ x, ResultEquation (model x) (sites x) (dst x) (value x)) :
    ReadyBtiStep.ExecEq (FeatureProgram.body feature model) (FeatureProgram.wrap feature (execSpec
        sites dst value hv)) := by
  intro x s ready
  cases hf : featureAt s.regs feature <;>
    simp only [FeatureProgram.body, FeatureGate.guard, FeatureProgram.wrap, Prog.run_test, hf,
      Bool.false_eq_true, ↓reduceIte, Prog.run_raise]
  · rfl
  · exact result_run legal (hm x) s ready

end IsaWitness.Std.VectorResult
