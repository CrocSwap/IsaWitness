/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Cycle.Proof.CalculationExit
public import IsaWitness.Std.Cycle.Proof.FpOnlyIntegral
public import IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralForms
public import IsaWitness.Std.Forms.ScalarFP.ScalarRoundIntegralNForms
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep

/-! # IntegralExit: scalar FP round-to-integral forms keep the relaxed FP form exit

`FRINT{A,I,M,N,P,X,Z}` and `FRINT{32,64}{X,Z}` (scalar): every decoded case is `AccessExit`. -/

open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem AccessExit.peek {W : Footprint} {x : State} {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, AccessExit W x (k v)) : AccessExit W x (.peek f k) := by
  intro G hG t hg hi u
  obtain ⟨h1, h2⟩ := h (f t.regs) _ (hG (f t.regs)) t ⟨hg, rfl⟩ hi u
  exact ⟨fun e he => h1 e (by rwa [Prog.run_peek] at he), fun he => h2 (by rwa [Prog.run_peek] at he)⟩

theorem AccessExit.scalarIntegral {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    (site : Nat) (bti current : Bool) (fixed : ToFixed.Rounding) (precise : Bool) (ftype : BitVec 2)
    (d n : Fin 32) :
    AccessExit W x (ScalarRoundIntegral.scalarProg R site bti current fixed precise ftype d n) := by
  have no : AccessExit W x (ScalarRoundIntegral.reject bti) := AccessExit.eodW bti AccessExit.undefined
  have prog : ∀ fmt mode, AccessExit W x (ScalarRoundIntegral.program (real := R) fmt precise mode d n) := by
    intro fmt mode
    unfold ScalarRoundIntegral.program
    exact AccessExit.calc fmt d d _ fun a c => FpOnly.integral (real := R) fmt mode precise a c
  have acc : ∀ fmt, AccessExit W x (ScalarRoundIntegral.accept R site bti current fmt fixed precise d n) := by
    intro fmt
    unfold ScalarRoundIntegral.accept
    apply AccessExit.closed.bump
    split
    · exact AccessExit.peek fun _ => AccessExit.eodW bti (prog _ _)
    · exact AccessExit.eodW bti (prog _ _)
  unfold ScalarRoundIntegral.scalarProg
  cases Format.select ftype with
  | none => exact no
  | some fmt =>
    cases fmt with
    | half => exact AccessExit.closed.test (acc .half) no
    | single => exact acc .single
    | double => exact acc .double

theorem AccessExit.scalarIntegralN {W : Footprint} {x : State} (R : Type) [SailReal R] [SailReal.Laws R]
    (bti current : Bool) (size : RoundIntegralN.Width) (ftype : BitVec 1) (d n : Fin 32) :
    AccessExit W x (ScalarRoundIntegralN.scalarProg R bti current size ftype d n) := by
  have no : AccessExit W x (ScalarRoundIntegralN.reject bti) := AccessExit.eodW bti AccessExit.undefined
  have prog : ∀ width mode, AccessExit W x (ScalarRoundIntegralN.program (real := R) width size mode d n) := by
    intro width mode
    unfold ScalarRoundIntegralN.program
    exact AccessExit.calc _ d d _ fun a c => FpOnly.integralN (real := R) width size mode a c
  unfold ScalarRoundIntegralN.scalarProg ScalarRoundIntegralN.accept
  refine AccessExit.closed.test ?_ no
  split
  · exact AccessExit.peek fun _ => AccessExit.eodW bti (prog _ _)
  · exact AccessExit.eodW bti (prog _ _)

private theorem accessFrintA : AccessForm ScalarRoundIntegral.FrintA.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintA.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintA.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintA.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintI : AccessForm ScalarRoundIntegral.FrintI.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintI.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintI.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintI.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintM : AccessForm ScalarRoundIntegral.FrintM.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintM.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintM.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintM.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintN : AccessForm ScalarRoundIntegral.FrintN.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintN.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintN.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintN.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintP : AccessForm ScalarRoundIntegral.FrintP.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintP.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintP.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintP.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintX : AccessForm ScalarRoundIntegral.FrintX.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintX.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintX.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintX.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrintZ : AccessForm ScalarRoundIntegral.FrintZ.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegral.FrintZ.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegral.FrintZ.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegral.FrintZ.tail
  exact AccessExit.scalarIntegral R _ _ _ _ _ _ _ _

private theorem accessFrint32x : AccessForm ScalarRoundIntegralN.Frint32x.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegralN.Frint32x.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegralN.Frint32x.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegralN.Frint32x.tail
  exact AccessExit.scalarIntegralN R _ _ _ _ _ _

private theorem accessFrint32z : AccessForm ScalarRoundIntegralN.Frint32z.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegralN.Frint32z.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegralN.Frint32z.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegralN.Frint32z.tail
  exact AccessExit.scalarIntegralN R _ _ _ _ _ _

private theorem accessFrint64x : AccessForm ScalarRoundIntegralN.Frint64x.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegralN.Frint64x.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegralN.Frint64x.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegralN.Frint64x.tail
  exact AccessExit.scalarIntegralN R _ _ _ _ _ _

private theorem accessFrint64z : AccessForm ScalarRoundIntegralN.Frint64z.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := ScalarRoundIntegralN.Frint64z.body) hd hs _ cs hc
  intro b
  unfold ScalarRoundIntegralN.Frint64z.body
  erw [Case.ofLawful_prog]
  unfold ScalarRoundIntegralN.Frint64z.tail
  exact AccessExit.scalarIntegralN R _ _ _ _ _ _

@[expose] noncomputable def formsFpIntegral : List Form :=
  [ScalarRoundIntegral.FrintA.form, ScalarRoundIntegral.FrintI.form, ScalarRoundIntegral.FrintM.form, ScalarRoundIntegral.FrintN.form, ScalarRoundIntegral.FrintP.form, ScalarRoundIntegral.FrintX.form, ScalarRoundIntegral.FrintZ.form, ScalarRoundIntegralN.Frint32x.form, ScalarRoundIntegralN.Frint32z.form, ScalarRoundIntegralN.Frint64x.form, ScalarRoundIntegralN.Frint64z.form]

theorem checkedFpIntegral : CheckedAccess formsFpIntegral := by
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintA.witness) rfl accessFrintA ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintI.witness) rfl accessFrintI ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintM.witness) rfl accessFrintM ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintN.witness) rfl accessFrintN ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintP.witness) rfl accessFrintP ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintX.witness) rfl accessFrintX ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegral.FrintZ.witness) rfl accessFrintZ ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegralN.Frint32x.witness) rfl accessFrint32x ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegralN.Frint32z.witness) rfl accessFrint32z ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegralN.Frint64x.witness) rfl accessFrint64x ?_
  refine CheckedAccess.cons (w := ScalarRoundIntegralN.Frint64z.witness) rfl accessFrint64z ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
