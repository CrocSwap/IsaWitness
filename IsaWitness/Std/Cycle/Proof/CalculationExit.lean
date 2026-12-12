/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.AccessOrdering
public import IsaWitness.Std.Cycle.Proof.FpOnlyNegated
public import IsaWitness.Std.Forms.ScalarFP.Programs
import all IsaWitness.Std.Model.SimdAccess.Defs

open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: only the guarded arithmetic body can set cumulative flags.
variable {W : Footprint} {x : State}

theorem AccessExit.format (ft : BitVec 2) {body : Format → Prog}
    (h : ∀ fmt, AccessExit W x (body fmt)) : AccessExit W x (formatProgram ft body) := by
  unfold formatProgram
  cases Format.select ft with
  | none => exact AccessExit.undefined
  | some fmt =>
    cases fmt with
    | half => exact AccessExit.closed.test (h .half) AccessExit.undefined
    | single => exact h .single
    | double => exact h .double

theorem AccessExit.calc {α : Type} (fmt : Format) (d src : Fin 32) (ops : Regs → α)
    {arith : α → BitVec 64 → Effects (BitVec fmt.bits)} (h : ∀ a ctrl, FpOnly (arith a ctrl)) :
    AccessExit W x (calculation fmt d src ops arith) := by
  unfold calculation
  apply AccessExit.checkFpen
  apply AccessExit.of_fpStop
  apply FpStop.peek
  intro a
  apply FpStop.peek
  intro ctrl
  exact FpStop.accumulate fmt d ctrl src (h a)

theorem AccessExit.negBody {α : Type} (src : Fin 32) (ops : Regs → α)
    {core : α → BitVec 64 → BitVec 128 → Prog}
    (h : ∀ a c s, FpStop (core a c s)) :
    AccessExit W x (NegatedArithmetic.bodyProg src ops core) := by
  unfold NegatedArithmetic.bodyProg
  apply AccessExit.checkFpen
  apply AccessExit.of_fpStop
  apply FpStop.peek
  intro a
  apply FpStop.peek
  intro c
  apply FpStop.merging
  intro b
  cases b
  · exact h a c _
  · exact FpStop.peek (h a c)

variable (real : Type) [SailReal real] [SailReal.Laws real]

theorem AccessExit.fadd (f : Fadd.Fields) : AccessExit W x (Fadd.program real f) := by
  unfold Fadd.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc
  intro a c
  apply FpOnly.fpAdd

theorem AccessExit.fsub (f : Fsub.Fields) : AccessExit W x (Fsub.program real f) := by
  unfold Fsub.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc
  intro a c
  apply FpOnly.fpSub

theorem AccessExit.fmul (f : Fmul.Fields) : AccessExit W x (Fmul.program real f) := by
  unfold Fmul.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc
  intro a c
  apply FpOnly.fpMul

theorem AccessExit.fdiv (f : Fdiv.Fields) : AccessExit W x (Fdiv.program real f) := by
  unfold Fdiv.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc
  intro a c
  apply FpOnly.fpDiv

theorem AccessExit.fmadd (f : Fmadd.Fields) : AccessExit W x (Fmadd.program real f) := by
  unfold Fmadd.program
  apply AccessExit.format
  intro fmt
  apply AccessExit.calc
  intro a c
  apply FpOnly.fpMulAdd

end
end IsaWitness.Std.Cycle.Proof

