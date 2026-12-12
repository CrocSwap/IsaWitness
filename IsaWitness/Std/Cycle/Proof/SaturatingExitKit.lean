/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.EffectsTerminal
public import IsaWitness.Std.Forms.VectorArithmetic.SaturatingResult
public import IsaWitness.Std.Kit.FeatureProgram
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet

/-! # SaturatingExitKit: saturating vector writes keep the relaxed FP form exit

A saturating result sets `FPSR.QC` and writes the vector register; neither step can fail, so the body after
the access guards is `FpStop` (vacuously), and the decoded BTI cases are `AccessExit`. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Forms.VectorArithmetic
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem SaturatingResult.store_returns {w : Nat} (dst : Fin 32) (result : BitVec w × Bool) :
    (SaturatingResult.store dst result).Returns := by
  unfold SaturatingResult.store
  split
  · intro s
    rw [Prog.run_setRegs]
    exact writeV_returns _ _ _
  · exact writeV_returns _ _

namespace AccessExit
variable {W : Footprint} {x : State}

theorem satProg {w : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec w × Bool) :
    AccessExit W x (SaturatingResult.prog sites dst value) := by
  unfold SaturatingResult.prog
  apply AccessExit.checkAdvSimd
  apply AccessExit.of_fpStop
  exact FpStop.control.bumps sites (FpStop.peek fun r => FpStop.of_returns (SaturatingResult.store_returns dst r))

theorem satGuarded {F : Type} {G : F → Type} {n : F → Nat} (geometry : (a : F) → Option (G a))
    (dst : F → Fin 32) (sites : (a : F) → G a → List Nat)
    (value : (a : F) → G a → Regs → BitVec (n a) × Bool)
    (h : ∀ a g, SimdAccess.ReadsRegs VectorResult.reads (value a g)) (a : F) :
    AccessExit W x ((SaturatingResult.guardedExec geometry dst sites value h).prog a) := by
  show AccessExit W x (match geometry a with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g => SaturatingResult.prog (sites a g) (dst a) (value a g))
  split
  · exact AccessExit.undefined
  · exact satProg _ _ _

theorem satExec {F : Type} {n : F → Nat} (sites : F → List Nat) (dst : F → Fin 32)
    (value : (a : F) → Regs → BitVec (n a) × Bool) (h : ∀ a, SimdAccess.ReadsRegs VectorResult.reads (value a))
    (a : F) : AccessExit W x ((SaturatingResult.exec sites dst value h).prog a) :=
  satProg _ _ _

theorem featureWrap {F : Type} (f : Feature) (E : BtiStep.ExecSpec F) (hE : ∀ a, AccessExit W x (E.prog a))
    (a : F) : AccessExit W x ((FeatureProgram.wrap f E).prog a) :=
  AccessExit.closed.test (hE a) AccessExit.undefined

theorem ite {c : Prop} [Decidable c] {p q : Prog} (hp : AccessExit W x p) (hq : AccessExit W x q) :
    AccessExit W x (if c then p else q) := by
  split
  · exact hp
  · exact hq

/-- A `SEE` raise leaves the state alone and is not a taken exception. -/
theorem raiseSee (msg : String) : AccessExit W x (.raise fun _ => .Error_See msg) := by
  intro G _ t _ _ u
  refine ⟨fun e he _ _ => ?_, fun he => ?_⟩
  · rw [Prog.run_raise] at he; cases he; rfl
  · rw [Prog.run_raise] at he; cases he

/-- Decoded BTI cases of a plain execution spec. -/
theorem btiCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (hd : W.Pairwise Exception.Disj) (hs : Loc.bInt .SEE ∈ W) (h : ∀ a, AccessExit W x (E.prog a)) :
    ∀ cs ∈ BtiStep.cases E see ks, ∀ (R : Type) [SailReal R] [SailReal.Laws R] a,
      AccessExit W x (cs.prog R a) := by
  intro cs hc R _ _ a
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact AccessExit.decodePrefix hd hs see ks (h a)
  · exact AccessExit.decodePrefix hd hs see ks (AccessExit.closed.test (AccessExit.bteCall _) (h a))

end AccessExit

end
end IsaWitness.Std.Cycle.Proof
