/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedEnc
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped357
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
import all IsaWitness.Std.Cycle.Proof.S3SysCalls
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.UnallocNoImpDef
public import IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.KeyedWitness
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.Registers.Defs

/-! # D363 non-vacuity: a generic `MRS` (CNTVCT_EL0) is in the structural land scope

`LandScopeQ357S` (D363) has no state conjunct, so a program that reaches the model's generic `MRS` path is in scope.
Witness: `MRS X0, CNTVCT_EL0` (0xD53BE040, `Mrs.Fields ⟨1,3,14,0,2,0⟩`). Its selector has no keyed user register, so
`Mrs.keyedBody` is the full body: `accessCheck` then `read 3 3 14 0 2 0`, after the BTI test. Both BTI programs satisfy
`CallArgs LandScopeQ357S (fun _ => True)`.
Controls at the call scope: PMXEVTYPER_EL0 (`read 3 3 9 13 1`) is in scope; PMXEVCNTR_EL0 (`read 3 3 9 13 2`, D357) and
the tempxt-clobbering `MSR` encodings (D322/D332/D335) are out of scope for every state.
-/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Forms.System

namespace IsaWitness.Std.Cycle.Proof.D363Sat
set_option autoImplicit false

public section

/-- `MRS X0, CNTVCT_EL0`. -/
@[expose] def cntvctFields : Mrs.Fields := ⟨1#1, 3#3, 14#4, 0#4, 2#3, 0#5⟩

theorem cntvct_encode : Mrs.encode cntvctFields = 0xD53BE040#32 := by decide

theorem cntvct_unkeyed : userRegister (Mrs.selector cntvctFields) = none := by decide +kernel

theorem cntvct_keyedBody (b : Bool) : Mrs.keyedBody b cntvctFields = Mrs.fullBody b cntvctFields := by
  unfold Mrs.keyedBody
  rw [cntvct_unkeyed]

/-- The two calls of the generic `MRS` path are in scope at every state. -/
theorem cntvct_access_inScope (u : State) :
    LandScopeQ357S u (Call.sys (.accessCheck (1#1 +++ cntvctFields.o0) cntvctFields.op1 cntvctFields.crn
      cntvctFields.crm cntvctFields.op2 cntvctFields.rt 1#1)) :=
  ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩

theorem cntvct_read_inScope (u : State) :
    LandScopeQ357S u (Call.sys (.read (2 + cntvctFields.o0.toNat : Nat) cntvctFields.op1.toNat cntvctFields.crn.toNat
      cntvctFields.crm.toNat cntvctFields.op2.toNat cntvctFields.rt.toNat)) := by
  refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
  · show NotImpDefEnc _ _
    unfold NotImpDefEnc SysImpOut; decide +kernel
  · show NotPmxevCntrEnc _ _ _ _ _
    unfold NotPmxevCntrEnc; decide +kernel

/-- **Non-vacuity (D363)**: both BTI programs of `MRS X0, CNTVCT_EL0` satisfy the structural land scope. -/
theorem cntvct_callArgs (b : Bool) :
    (BtiStep.decodePrefix Mrs.form.seeIndex [] (Mrs.keyedBody b cntvctFields)).CallArgs @LandScopeQ357S (fun _ => True) := by
  rw [cntvct_keyedBody]
  cases b <;>
  simp only [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Mrs.fullBody, Mrs.fullExec, EodCases.eodW,
    EodCases.bteCall, callBody, beforeCall, Prog.CallArgs] <;>
  repeat (first
    | exact cntvct_access_inScope _
    | exact cntvct_read_inScope _
    | exact ⟨⟨trivial, trivial⟩, trivial⟩
    | exact trivial
    | intro _
    | apply And.intro
    | simp only [Prog.CallArgs])

/-- Positive control: PMXEVTYPER_EL0 (`op2 = 1`) is in scope. -/
theorem pmxevtyper_inScope (u : State) (t : Nat) : LandScopeQ357S u (Call.sys (.read 3 3 9 13 1 t)) := by
  refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
  · show NotImpDefEnc _ _
    unfold NotImpDefEnc SysImpOut; decide +kernel
  · show NotPmxevCntrEnc _ _ _ _ _
    unfold NotPmxevCntrEnc; decide +kernel

/-- Negative control (D357): PMXEVCNTR_EL0 `MRS` is out of scope at every state. -/
theorem pmxevcntr_outOfScope (u : State) (t : Nat) : ¬ LandScopeQ357S u (Call.sys (.read 3 3 9 13 2 t)) :=
  fun h => h.2 ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative control (D322): the PMU tempxt `MSR` (PMXEVCNTR_EL0 write) is out of scope at every state. -/
theorem msr_pmu_outOfScope (u : State) (t : Nat) : ¬ LandScopeQ357S u (Call.sys (.write 3 3 9 13 2 t)) :=
  fun h => h.1.2.2.1.1 ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩⟩

/-- Negative control (D332): the debug tempxt `MSR` (`op0 = 2, CRn = 0, op2 = 5`) is out of scope at every state. -/
theorem msr_dbg_outOfScope (u : State) (crm t : Nat) : ¬ LandScopeQ357S u (Call.sys (.write 2 0 0 crm 5 t)) :=
  fun h => h.1.2.2.2.1 ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Negative control (D335): the GIC tempxt `MSR` (`3 0 12 12 3`) is out of scope at every state. -/
theorem msr_gic_outOfScope (u : State) (t : Nat) : ¬ LandScopeQ357S u (Call.sys (.write 3 0 12 12 3 t)) :=
  fun h => h.1.2.2.2.2 ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)⟩

end

end IsaWitness.Std.Cycle.Proof.D363Sat
