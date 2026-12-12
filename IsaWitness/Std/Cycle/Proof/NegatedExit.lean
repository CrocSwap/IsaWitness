/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Forms.ScalarFP.NegatedArithmeticForms
public import IsaWitness.Std.Forms.ScalarFP.PrecisionForm
public import IsaWitness.Std.Cycle.Proof.FpOnlyPrecision
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

open Forms.ScalarFP.NegatedArithmetic

-- CORE: reject invalid selectors before any arithmetic, retaining end-of-decode checks.
theorem AccessExit.negSelect {W : Footprint} {x : State} (b : Bool) (ft : BitVec 2)
    {k : Format → Prog} (h : ∀ fmt, AccessExit W x (k fmt)) :
    AccessExit W x (selectProgram b ft k) := by
  have no : AccessExit W x (reject b) := AccessExit.eodW b AccessExit.undefined
  unfold selectProgram
  cases Format.select ft with
  | none => exact no
  | some fmt =>
    cases fmt with
    | half => exact AccessExit.closed.test (h .half) no
    | single => exact h .single
    | double => exact h .double

private theorem accessFmsub : AccessForm Fmsub.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fmsub.body) hd hs _ cs hc
  intro b
  unfold Fmsub.body
  erw [Case.ofLawful_prog]
  apply AccessExit.negSelect
  intro fmt
  apply AccessExit.eodW
  apply AccessExit.negBody
  intro args ctrl seed
  apply FpStop.fusedCore

private theorem accessFnmadd : AccessForm Fnmadd.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fnmadd.body) hd hs _ cs hc
  intro b
  unfold Fnmadd.body
  erw [Case.ofLawful_prog]
  apply AccessExit.negSelect
  intro fmt
  apply AccessExit.eodW
  apply AccessExit.negBody
  intro args ctrl seed
  apply FpStop.fusedCore

private theorem accessFnmsub : AccessForm Fnmsub.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fnmsub.body) hd hs _ cs hc
  intro b
  unfold Fnmsub.body
  erw [Case.ofLawful_prog]
  apply AccessExit.negSelect
  intro fmt
  apply AccessExit.eodW
  apply AccessExit.negBody
  intro args ctrl seed
  apply FpStop.fusedCore

private theorem accessFnmul : AccessForm Fnmul.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fnmul.body) hd hs _ cs hc
  intro b
  unfold Fnmul.body
  erw [Case.ofLawful_prog]
  apply AccessExit.negSelect
  intro fmt
  apply AccessExit.eodW
  apply AccessExit.negBody
  intro args ctrl seed
  apply FpStop.mulCore

private theorem accessFcvt : AccessForm Fcvt.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := Fcvt.body) hd hs _ cs hc
  intro b
  unfold Fcvt.body
  erw [Case.ofLawful_prog]
  unfold Fcvt.tail
  split
  · exact AccessExit.eodW b AccessExit.undefined
  · apply AccessExit.eodW
    apply AccessExit.calc
    intro op ctrl
    apply FpOnly.convertPrecision

@[expose] noncomputable def formsFpNegPrecision : List Form :=
  [Fmsub.form, Fnmadd.form, Fnmsub.form, Fnmul.form, Fcvt.form]

theorem checkedFpNegPrecision : CheckedAccess formsFpNegPrecision := by
  refine CheckedAccess.cons (w := Fmsub.witness) rfl accessFmsub ?_
  refine CheckedAccess.cons (w := Fnmadd.witness) rfl accessFnmadd ?_
  refine CheckedAccess.cons (w := Fnmsub.witness) rfl accessFnmsub ?_
  refine CheckedAccess.cons (w := Fnmul.witness) rfl accessFnmul ?_
  refine CheckedAccess.cons (w := Fcvt.witness) rfl accessFcvt ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof

