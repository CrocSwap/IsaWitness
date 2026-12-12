/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3LandScopeKinds
public import IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
public import IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Forms.System.Immediate
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.Forms.System.Sysl
import all IsaWitness.Std.Forms.System.Sysp
import all IsaWitness.Std.Forms.System.Sysp.Defs
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Keyed
import all IsaWitness.Std.Forms.System.Registers.Defs
public meta import Lean
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3SysCalls

/-!
# A30 (system forms): `LandScopeQ` at the six system forms (census A30, decision 283)

MRS, MSR (register) and MSR (immediate) make only `.sys` calls `LandScopeQ` does not restrict (`accessCheck`,
`read`, `write`, `writePState`) and `.userSys` calls. SYS (`instr`), SYSL (`instrR`) and SYSP (`instr128`) meet it
when their fields are outside the IMPLEMENTATION DEFINED space (`SysImpOut 1 CRn`), and SYS also outside DC GVA /
GZVA (`SysTagZeroOut`). The programs are walked as in `S3CallsQ6` (`ca_step`, `ca_kont`, `ca_delta`); each call goal is
closed by `land_call`.
-/

open Lean Elab Tactic Meta
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof.S3CallArgsAuto

namespace IsaWitness.Std.Cycle.Proof.S3LandScope

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- Close a `LandScopeQ` call goal: unrestricted calls are `True`; the restricted ones from the field facts. -/
macro "land_call" : tactic =>
  `(tactic| (intro s hG; first
    | exact trivial
    | (simp only [LandScopeQ, CallScopeQ, SysImpScope, SysTagZeroScope]; first
        | trivial
        | assumption
        | exact ⟨‹_›, ‹_›⟩
        | (constructor <;> assumption))))

macro "land_cases" : tactic =>
  `(tactic| (
    intro c hc _ _ _
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_step | land_call | ca_kont | (intro _) | split | contradiction | ca_delta)))

/-! ## Field facts for the restricted calls -/

private theorem crnImp : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b1011#4 ||
    integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b1111#4) = (c == 11#4 || c == 15#4) := by decide +kernel

private theorem crnImpC : ∀ c : BitVec 4, (integer_subrange ((Sail.Int.toNatChecked (c.toNat : Int) : Nat) : Int) 3 0 == 0b1011#4 ||
    integer_subrange ((Sail.Int.toNatChecked (c.toNat : Int) : Nat) : Int) 3 0 == 0b1111#4) = (c == 11#4 || c == 15#4) := by
  decide +kernel

private theorem op0One : (integer_subrange (1 : Int) 1 0 == 0b01#2 || integer_subrange (1 : Int) 1 0 == 0b11#2) = true := by
  decide +kernel

private theorem crmGva : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b0100#4) = (c == 4#4) := by
  decide +kernel
private theorem crnGva : ∀ c : BitVec 4, (integer_subrange ((c.toNat : Nat) : Int) 3 0 == 0b0111#4) = (c == 7#4) := by
  decide +kernel
private theorem op0Gva : (integer_subrange (1 : Int) 1 0 == 0b01#2) = true := by decide +kernel
private theorem op1Gva : ∀ c : BitVec 3, (integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b011#3) = (c == 3#3) := by
  decide +kernel
private theorem op2Gva : ∀ c : BitVec 3, (integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b011#3 ||
    integer_subrange ((c.toNat : Nat) : Int) 2 0 == 0b100#3) = (c == 3#3 || c == 4#3) := by decide +kernel

/-- `SysImpOut` at `op0 = 1` from the `CRn` field. -/
theorem sysImpOut_of {crn : BitVec 4} (h : (crn == 11#4 || crn == 15#4) = false) :
    SysImpOut 1 ((crn.toNat : Nat) : Int) := by
  unfold SysImpOut; rw [op0One, crnImp, h]; rfl

theorem sysImpOut_of_checked {crn : BitVec 4} (h : (crn == 11#4 || crn == 15#4) = false) :
    SysImpOut 1 ((Sail.Int.toNatChecked (crn.toNat : Int) : Nat) : Int) := by
  unfold SysImpOut; rw [op0One, crnImpC, h]; rfl

/-- `SysTagZeroOut` at `op0 = 1` from the fields. -/
theorem sysTagZeroOut_of {op1 op2 : BitVec 3} {crn crm : BitVec 4}
    (h : (op1 == 3#3 && crn == 7#4 && crm == 4#4 && (op2 == 3#3 || op2 == 4#3)) = false) :
    SysTagZeroOut 1 ((op1.toNat : Nat) : Int) ((crn.toNat : Nat) : Int) ((crm.toNat : Nat) : Int) ((op2.toNat : Nat) : Int) := by
  unfold SysTagZeroOut
  rw [crmGva, crnGva, op0Gva, op1Gva, op2Gva]
  revert h
  cases (op1 == 3#3) <;> cases (crn == 7#4) <;> cases (crm == 4#4) <;> cases (op2 == 3#3 || op2 == 4#3) <;> simp

/-! ## The six system forms -/

set_option hygiene false in
macro "land_sys_walk" : tactic =>
  `(tactic| (
    cases_head hc
    repeat' (rcases hc with _ | ⟨_, hc⟩)
    all_goals repeat' (first | ca_step | land_call | ca_kont | (intro _) | split | contradiction | ca_delta)))

public section

theorem land_Mrs : ∀ c ∈ (Forms.System.Mrs.keyedWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  land_cases

theorem land_Msr : ∀ c ∈ (Forms.System.Msr.keyedWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  land_cases

theorem land_MsrImmediate : ∀ c ∈ (Forms.System.MsrImmediate.fullWitness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  land_cases

/-- SYS: outside the IMPLEMENTATION DEFINED space and DC GVA / GZVA. -/
theorem land_Sys (c : Case (Forms.System.Sys.fullWitness).spec.Fields) (hc : c ∈ (Forms.System.Sys.fullWitness).spec.cases)
    (real : Type) [SailReal real] (x : (Forms.System.Sys.fullWitness).spec.Fields)
    (hImp : (x.crn == 11#4 || x.crn == 15#4) = false)
    (hGva : (x.op1 == 3#3 && x.crn == 7#4 && x.crm == 4#4 && (x.op2 == 3#3 || x.op2 == 4#3)) = false) :
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  have hI := sysImpOut_of hImp
  have hT := sysTagZeroOut_of hGva
  land_sys_walk

/-- SYSL: outside the IMPLEMENTATION DEFINED space. -/
theorem land_Sysl (c : Case (Forms.System.Sysl.fullWitness).spec.Fields) (hc : c ∈ (Forms.System.Sysl.fullWitness).spec.cases)
    (real : Type) [SailReal real] (x : (Forms.System.Sysl.fullWitness).spec.Fields)
    (hImp : (x.crn == 11#4 || x.crn == 15#4) = false) :
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  have hI := sysImpOut_of hImp
  land_sys_walk

/-- SYSP: outside the IMPLEMENTATION DEFINED space. -/
theorem land_Sysp (c : Case (Forms.System.Sysp.fullWitness).spec.Fields) (hc : c ∈ (Forms.System.Sysp.fullWitness).spec.cases)
    (real : Type) [SailReal real] (x : (Forms.System.Sysp.fullWitness).spec.Fields)
    (hImp : (x.crn == 11#4 || x.crn == 15#4) = false) :
    (c.prog real x).CallArgs @LandScopeQ (fun _ => True) := by
  have hI := sysImpOut_of_checked hImp
  land_sys_walk

end

end IsaWitness.Std.Cycle.Proof.S3LandScope
