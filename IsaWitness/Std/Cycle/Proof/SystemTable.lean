/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.OtherCheckedExit
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

/-! # SystemTable: the 41 system residual forms, isolated by call kind

* `systemCensusCandidates` (25): no `sys`, `userSys`, `sysInstr128`, `timedWait`, `callSupervisor` or
  `checkSupervisorTrap` call, so the census call condition of `CensusFaultForm` holds
  (`systemCensusCandidates_calls`).
* `systemUserSys` (7: CHKFEAT, CSDB, ESB, HINT, SEVL, WFE, WFI): `userSys` calls.
* `systemSys` (6: MRS, MSR register, MSR immediate, SYS, SYSL, SYSP): `sys` calls.
* `systemSupervisor` (SVC): `callSupervisor` and `checkSupervisorTrap`.
* `systemTimedWait` (WFET, WFIT): `timedWait`. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def systemCensusCandidates : List Form :=
  [.«autia_aarch64_instrs_integer_pac_autia_hint»,
   .«autib_aarch64_instrs_integer_pac_autib_hint»,
   .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
   .«clrbhb_aarch64_instrs_system_hints»,
   .«dgh_aarch64_instrs_system_hints»,
   .«nop_aarch64_instrs_system_hints»,
   .«psb_aarch64_instrs_system_hints»,
   .«sev_aarch64_instrs_system_hints»,
   .«tsb_aarch64_instrs_system_hints»,
   .«yield_aarch64_instrs_system_hints»,
   .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
   .«dmb_aarch64_instrs_system_barriers_dmb»,
   .«dsb_aarch64_instrs_system_barriers_dsb»,
   .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
   .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
   .«hvc_aarch64_instrs_system_exceptions_runtime_hvc»,
   .«isb_aarch64_instrs_system_barriers_isb»,
   .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
   .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
   .«sb_aarch64_instrs_system_barriers_sb»,
   .«smc_aarch64_instrs_system_exceptions_runtime_smc»,
   .«udf_perm_undef_aarch64_instrs_udf»,
   .«xpac_aarch64_instrs_integer_pac_strip_hint»]

@[expose] def systemUserSys : List Form :=
  [.«chkfeat_aarch64_instrs_system_hints»,
   .«csdb_aarch64_instrs_system_hints»,
   .«esb_aarch64_instrs_system_hints»,
   .«hint_aarch64_instrs_system_hints»,
   .«sevl_aarch64_instrs_system_hints»,
   .«wfe_aarch64_instrs_system_hints»,
   .«wfi_aarch64_instrs_system_hints»]

@[expose] def systemSys : List Form :=
  [.«mrs_aarch64_instrs_system_register_system»,
   .«msr_reg_aarch64_instrs_system_register_system»,
   .«msr_imm_aarch64_instrs_system_register_cpsr»,
   .«sys_aarch64_instrs_system_sysops»,
   .«sysl_aarch64_instrs_system_sysops»,
   .«sysp_aarch64_instrs_system_sysops_128»]

@[expose] def systemSupervisor : List Form :=
  [.«svc_aarch64_instrs_system_exceptions_runtime_svc»]

@[expose] def systemTimedWait : List Form :=
  [.«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
   .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»]

theorem residualOther_split : ∀ f ∈ residualOther,
    f ∈ systemCensusCandidates ∨ f ∈ systemUserSys ∨ f ∈ systemSys ∨ f ∈ systemSupervisor ∨
      f ∈ systemTimedWait := by
  decide +kernel

theorem systemTable_lengths : systemCensusCandidates.length = 25 ∧ systemUserSys.length = 7 ∧
    systemSys.length = 6 ∧ systemSupervisor.length = 1 ∧ systemTimedWait.length = 2 := by
  decide +kernel

/-- The census call condition (first conjunct of `CensusFaultForm`) for the 25 candidates. -/
theorem systemCensusCandidates_calls : ∀ f ∈ systemCensusCandidates, ∀ w : FormWitness f,
    fullInventory f = some w → ∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
      .timedWait, .callSupervisor, .checkSupervisorTrap] := by
  have h : ∀ f ∈ systemCensusCandidates, ((fullInventory f).map fun w => w.effects.calls.all fun k =>
      !([CallKind.sys, .userSys, .sysInstr128, .timedWait, .callSupervisor, .checkSupervisorTrap].contains k)) =
      some true := by
    decide +kernel
  intro f hf w hw k hk bad
  have e := h f hf
  rw [hw] at e
  simp only [Option.map_some, Option.some.injEq, List.all_eq_true] at e
  have := e k hk
  simp_all

theorem systemUserSys_calls : ∀ f ∈ systemUserSys, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.userSys ∈ w.effects.calls := by
  have h : ∀ f ∈ systemUserSys, ((fullInventory f).map fun w => w.effects.calls.contains .userSys) = some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemSys_calls : ∀ f ∈ systemSys, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.sys ∈ w.effects.calls := by
  have h : ∀ f ∈ systemSys, ((fullInventory f).map fun w => w.effects.calls.contains .sys) = some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemSupervisor_calls : ∀ f ∈ systemSupervisor, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.callSupervisor ∈ w.effects.calls := by
  have h : ∀ f ∈ systemSupervisor, ((fullInventory f).map fun w => w.effects.calls.contains .callSupervisor) =
      some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

theorem systemTimedWait_calls : ∀ f ∈ systemTimedWait, ∀ w : FormWitness f,
    fullInventory f = some w → CallKind.timedWait ∈ w.effects.calls := by
  have h : ∀ f ∈ systemTimedWait, ((fullInventory f).map fun w => w.effects.calls.contains .timedWait) =
      some true := by
    decide +kernel
  intro f hf w hw
  have e := h f hf
  rw [hw] at e
  simpa using e

end
end IsaWitness.Std.Cycle.Proof
