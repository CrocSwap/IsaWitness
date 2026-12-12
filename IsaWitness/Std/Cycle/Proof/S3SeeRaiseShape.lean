/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3HeavyVecFix
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Forms.System.ImmediateComplete

/-!
# Where a SEE raiser raises `Error_See`

The 14 forms of `seeRaiserForms` raise `Error_See` only at the top of the body: the program is
`decodePrefix see ks B` and `B` splits (an `if` / `match` / `Option.elim` over the fields) into a bare `raise` of
`Error_See` and branches that are `NoSee` (or raise another kind). So a run ending in `Error_See` has the field
condition `G` of the raise branch, and it ends at the start state with `SEE := see` and the draw sites `ks` advanced.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.BtiStep
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore IsaWitness.Std.Cycle.Proof.S3SeeRaisesFp IsaWitness.Std.Cycle.Proof.S3RaisesMore
open IsaWitness.Std.Cycle.Proof.S3SeeRaisesKern IsaWitness.Std.Cycle.Proof.S3SeeCleanForms

namespace IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

public section

theorem bumps_drawsSafe (ks : List Nat) (p : Prog) (h : (bumps ks p).DrawsSafe) : p.DrawsSafe := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact ih (by simpa [bumps, List.foldr, Prog.DrawsSafe] using h)

/-- The prefix: `SEE := see`, then the draw sites `ks`, then the body. -/
theorem prefix_run {see : Int} {ks : List Nat} {B : Prog} (hD : (decodePrefix see ks B).DrawsSafe)
    {s : State} {r : EStateM.Result (Error exception) State Unit} (h : (decodePrefix see ks B).run s = r) :
    B.DrawsSafe ∧ B.run (bumpsState ks { s with regs := Register.SEE.set see s.regs }) = r := by
  unfold decodePrefix at h hD
  rw [Prog.run_setRegs, run_bumps] at h
  exact ⟨bumps_drawsSafe ks _ (by simpa [Prog.DrawsSafe] using hD), h⟩

/-- `see_raise_eod hP W SP [us]`: forms whose cases are `EodCases.cases`, body unfolded by `us`. -/
syntax "see_raise_eod " term:max ident ident " [" ident,* "]" : tactic
macro_rules
  | `(tactic| see_raise_eod $hp:term $w:ident $sp:ident [$[$us:ident],*]) =>
  `(tactic| (
    intro c hc real _ x s t e hD h hs
    have hC := ($w).effects.calls_ok c hc real x
    have hq : CallKind.query ∉ ($w).effects.calls := by decide
    revert hC hq
    simp only [$w:ident, $sp:ident, EodCases.spec, EodCases.cases] at hc
    rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
    · intro hC hq
      dsimp only [EodCases.caseB] at hC h hD
      replace hC := S3SeeCleanForms.calls_decodePrefix_inv hC
      obtain ⟨hD, h⟩ := prefix_run hD h
      unfold $[$us:ident]* at hC hD h
      try unfold Option.elim at hC hD h
      split at h <;>
      first
      | (rw [Prog.run_raise] at h; cases h; exact absurd hs (by decide))
      | (rw [Prog.run_raise] at h; cases h
         exact ⟨by first | assumption | exact ⟨_, ‹_›⟩ | (simp_all; done), _, rfl⟩)
      | (try simp only [*, ↓reduceIte, Bool.false_eq_true] at hC hD
         exact absurd ((Prog.NoSee.of_raises_calls see_not_mem_seeFreeKinds hq (by first | srk_close | kern_close) hC).run
           $hp hD h) (by rw [hs]; decide))))

/-- `see_raise_real hP W SP body converted`: forms whose cases are `RealEndOfDecode.cases`, body a lawful `converted`. -/
syntax "see_raise_real " term:max ident ident ident ident : tactic
macro_rules
  | `(tactic| see_raise_real $hp:term $w:ident $sp:ident $b:ident $cv:ident) =>
  `(tactic| (
    intro c hc real _ _ x s t e hD h hs
    have hC := ($w).effects.calls_ok c hc real x
    have hq : CallKind.query ∉ ($w).effects.calls := by decide
    revert hC hq
    simp only [$w:ident, $sp:ident, Forms.ScalarFP.Sign.RealEndOfDecode.spec,
      Forms.ScalarFP.Sign.RealEndOfDecode.cases] at hc
    rcases hc with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;>
    · intro hC hq
      try simp only [Forms.ScalarFP.Sign.RealEndOfDecode.caseB] at hC h hD
      replace hC := S3SeeCleanForms.calls_decodePrefix_inv hC
      obtain ⟨hD, h⟩ := prefix_run hD h
      unfold $b:ident at hC hD h
      simp only [Case.ofLawful, ‹SailReal.Laws real›, dite_true] at hC hD h
      unfold $cv:ident at hC hD h
      split at h <;>
      first
      | (rw [Prog.run_raise] at h; cases h; exact absurd hs (by decide))
      | (rw [Prog.run_raise] at h; cases h
         exact ⟨by first | assumption | exact ⟨_, ‹_›⟩ | (simp_all; done), _, rfl⟩)
      | (try simp only [*, ↓reduceIte, Bool.false_eq_true] at hC hD
         exact absurd ((Prog.NoSee.of_raises_calls see_not_mem_seeFreeKinds hq (by first | srk_close | kern_close) hC).run
           $hp hD h) (by rw [hs]; decide))))

theorem raise_Rshrn (hP : PrimNoSee) : ∀ c ∈ (Forms.VectorArithmetic.Rshrn.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.VectorArithmetic.Rshrn.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (x.immh = 0#4) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 744 s.regs } := by
  see_raise_eod hP Forms.VectorArithmetic.Rshrn.witness Forms.VectorArithmetic.Rshrn.spec [Forms.VectorArithmetic.Rshrn.body]

theorem raise_SqrshrnVector (hP : PrimNoSee) : ∀ c ∈ (Forms.VectorArithmetic.SqrshrnVector.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.VectorArithmetic.SqrshrnVector.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (x.immh = 0#4) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 920 s.regs } := by
  see_raise_eod hP Forms.VectorArithmetic.SqrshrnVector.witness Forms.VectorArithmetic.SqrshrnVector.spec [Forms.VectorArithmetic.SqrshrnVector.body]

theorem raise_UqrshrnVector (hP : PrimNoSee) : ∀ c ∈ (Forms.VectorArithmetic.UqrshrnVector.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.VectorArithmetic.UqrshrnVector.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (x.immh = 0#4) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 924 s.regs } := by
  see_raise_eod hP Forms.VectorArithmetic.UqrshrnVector.witness Forms.VectorArithmetic.UqrshrnVector.spec [Forms.VectorArithmetic.UqrshrnVector.body]

theorem raise_SqrshrunVector (hP : PrimNoSee) : ∀ c ∈ (Forms.VectorArithmetic.SqrshrunVector.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.VectorArithmetic.SqrshrunVector.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (x.immh = 0#4) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 928 s.regs } := by
  see_raise_eod hP Forms.VectorArithmetic.SqrshrunVector.witness Forms.VectorArithmetic.SqrshrunVector.spec [Forms.VectorArithmetic.SqrshrunVector.body]

theorem raise_MsrImmediate (hP : PrimNoSee) : ∀ c ∈ (Forms.System.MsrImmediate.fullWitness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.MsrImmediate.fullWitness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (∃ next, Forms.System.MsrImmediate.routingError x = some next) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 703 s.regs } := by
  see_raise_eod hP Forms.System.MsrImmediate.fullWitness Forms.System.MsrImmediate.fullSpec [Forms.System.MsrImmediate.fullBody]

theorem raise_Hint (hP : PrimNoSee) : ∀ c ∈ (Forms.System.Hint.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.Hint.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (∃ n, Forms.System.Hint.kind x.CRm x.op2 = .see n) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 104 s.regs } := by
  see_raise_eod hP Forms.System.Hint.witness Forms.System.Hint.spec [Forms.System.Hint.body]

theorem raise_PaciaHint (hP : PrimNoSee) : ∀ c ∈ (Forms.System.PaciaHint.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.PaciaHint.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (Forms.System.PacHint.select x.link x.second = none) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 712 s.regs } := by
  see_raise_eod hP Forms.System.PaciaHint.witness Forms.System.PaciaHint.spec [Forms.System.PaciaHint.program, Forms.System.PacAddHint.program]

theorem raise_PacibHint (hP : PrimNoSee) : ∀ c ∈ (Forms.System.PacibHint.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.PacibHint.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (Forms.System.PacHint.select x.link x.second = none) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 714 s.regs } := by
  see_raise_eod hP Forms.System.PacibHint.witness Forms.System.PacibHint.spec [Forms.System.PacibHint.program, Forms.System.PacAddHint.program]

theorem raise_Autia (hP : PrimNoSee) : ∀ c ∈ (Forms.System.Autia.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.Autia.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (Forms.System.PacHint.select x.link x.second = none) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 63 s.regs } := by
  see_raise_eod hP Forms.System.Autia.witness Forms.System.Autia.spec [Forms.System.Autia.body, Forms.System.PacHint.body]

theorem raise_Autib (hP : PrimNoSee) : ∀ c ∈ (Forms.System.Autib.witness).spec.cases,
    ∀ (real : Type) [SailReal real] (x : (Forms.System.Autib.witness).spec.Fields) (s t : State) (e : exception),
      (c.prog real x).DrawsSafe → (c.prog real x).run s = .error (.User e) t → IsSEE e = true →
      (Forms.System.PacHint.select x.link x.second = none) ∧ ∃ ks, t = bumpsState ks { s with regs := Register.SEE.set 65 s.regs } := by
  see_raise_eod hP Forms.System.Autib.witness Forms.System.Autib.spec [Forms.System.Autib.body, Forms.System.PacHint.body]

end

end IsaWitness.Std.Cycle.Proof.S3SeeRaiseShape
