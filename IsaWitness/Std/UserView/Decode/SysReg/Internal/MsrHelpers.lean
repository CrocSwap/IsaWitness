/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0

public section

/-! Shared EL0-reachable helper lemmas for `AArch64_AutoGen_SysRegWrite` and `AArch64_SysRegWrite`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option Elab.async false

#ka_gen ArmFull.Functions.EDSCR_read
#ka_gen ArmFull.Functions.EL2Enabled
#ka_gen ArmFull.Functions.ELIsInHost
#ka_gen ArmFull.Functions.IsInHost
#ka_gen ArmFull.Functions.SCTLR_read
#ka_gen ArmFull.Functions.HaveEL
#ka_gen ArmFull.Functions.IsFeatureImplemented
#ka_gen ArmFull.Functions.EffectiveHCR_EL2_NVx
#ka_gen ArmFull.Functions.EffectiveHCR_EL2_E2H
#ka_gen ArmFull.Functions.EffectiveTGE
#ka_gen ArmFull.Functions.IsSecureEL2Enabled
#ka_gen ArmFull.Functions.ExceptionSyndrome
#ka_gen ArmFull.Functions.ThisInstrAddr
#ka_gen ArmFull.Functions.ThisInstr
#ka_gen ArmFull.Functions.IsHighestEL
#ka_gen ArmFull.Functions.Halted
#ka_gen ArmFull.Functions.HaveSecureState
#ka_gen ArmFull.Functions.EffectiveSCR_EL3_NS
#ka_gen ArmFull.Functions.HaveRME
#ka_gen ArmFull.Functions.HaveSecureEL2Ext
#ka_gen ArmFull.Functions.Unreachable

namespace KAAuto.ArmFull.Functions
theorem SecurityStateAtEL : ∀ el, KeepsA64EL0 (_root_.ArmFull.Functions.SecurityStateAtEL el) := by
  intro el; unfold _root_.ArmFull.Functions.SecurityStateAtEL
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)
end KAAuto.ArmFull.Functions

#ka_gen ArmFull.Functions.IsCurrentSecurityState
#ka_gen ArmFull.Functions.EffectiveMDSELR_EL1_BANK
#ka_gen ArmFull.Functions.ICC_SRE_EL1_read
#ka_gen ArmFull.Functions.MPAM3_EL3_read
#ka_gen ArmFull.Functions.PhysicalCountInt
#ka_gen ArmFull.Functions.DBGDTR_EL0_write
#ka_gen ArmFull.Functions.AMEVCNTR0_EL0_set
#ka_gen ArmFull.Functions.IsG1ActivityMonitorImplemented
#ka_gen ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented
#ka_gen ArmFull.Functions.AArch64_GetNumEventCountersAccessible
#ka_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field
#ka_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field
#ka_gen ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field
#ka_gen ArmFull.Functions.__set_CNTHPS_CTL_EL2
#ka_gen ArmFull.Functions.__set_CNTHP_CTL_EL2
#ka_gen ArmFull.Functions.__set_CNTHVS_CTL_EL2
#ka_gen ArmFull.Functions.__set_CNTHV_CTL_EL2
#ka_gen ArmFull.Functions.__set_CNTP_CTL_EL0
#ka_gen ArmFull.Functions.__set_CNTV_CTL_EL0
#ka_gen ArmFull.Functions.__set_FPCR
#ka_gen ArmFull.Functions.__set_PMCR_EL0
#ka_gen ArmFull.Functions.SetPSTATE_SVCR
#ka_gen ArmFull.Functions.HaveFGTExt
#ka_gen ArmFull.Functions.HaveIDSExt
#ka_gen ArmFull.Functions.HaveFeatTIDCP1
#ka_gen ArmFull.Functions.AArch32_CurrentCond
#ka_gen ArmFull.Functions.ConstrainUnpredictableBool

namespace KAAuto.ArmFull.Functions
theorem read_gpr : ∀ n, KeepsA64EL0 (_root_.ArmFull.Functions.read_gpr n) := by
  intro n; unfold _root_.ArmFull.Functions.read_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => exact ka_read _
  | _ + 30 => exact ka_read _

theorem write_gpr : ∀ n v, KeepsA64EL0 (_root_.ArmFull.Functions.write_gpr n v) := by
  intro n v; unfold _root_.ArmFull.Functions.write_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
      exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  | _ + 30 => exact ka_write _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem get_R : ∀ n, KeepsA64EL0 (_root_.ArmFull.Functions.get_R n) := by
  intro n; unfold _root_.ArmFull.Functions.get_R; ka_steps_no_unfold

theorem set_R : ∀ n v, KeepsA64EL0 (_root_.ArmFull.Functions.set_R n v) := by
  intro n v; unfold _root_.ArmFull.Functions.set_R; ka_steps_no_unfold

theorem X_read : ∀ n w, KeepsA64EL0 (_root_.ArmFull.Functions.X_read n w) := by
  intro n w; unfold _root_.ArmFull.Functions.X_read; ka_steps_no_unfold

theorem X_set : ∀ n w v, KeepsA64EL0 (_root_.ArmFull.Functions.X_set n w v) := by
  intro n w v; unfold _root_.ArmFull.Functions.X_set; ka_steps_no_unfold

theorem ConditionHolds : ∀ cond, KeepsA64EL0 (_root_.ArmFull.Functions.ConditionHolds cond) := by
  intro cond; unfold _root_.ArmFull.Functions.ConditionHolds
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)

theorem ConditionSyndrome : ∀ u, KeepsA64EL0 (_root_.ArmFull.Functions.ConditionSyndrome u) := by
  intro u; unfold _root_.ArmFull.Functions.ConditionSyndrome; ka_steps_no_unfold

theorem AArch64_SystemAccessTrapSyndrome : ∀ instr ec,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome instr ec) := by
  intro instr ec; unfold _root_.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome
  ka_steps_no_unfold
  all_goals (split <;> ka_steps_no_unfold)

theorem AArch64_SystemAccessTrap : ∀ el ec,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_SystemAccessTrap el ec) := by
  intro el ec; unfold _root_.ArmFull.Functions.AArch64_SystemAccessTrap; ka_steps_no_unfold

theorem AArch64_ImpDefSysRegWrite : ∀ op0 op1 crn crm op2 t,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite op0 op1 crn crm op2 t) := by
  intro op0 op1 crn crm op2 t; unfold _root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite; ka_steps_no_unfold

theorem AArch64_UnallocatedSysRegAccess : ∀ op0 op1 crn op2 crm r t,
    KeepsA64EL0 (_root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm r t) := by
  intro op0 op1 crn op2 crm r t
  unfold _root_.ArmFull.Functions.AArch64_UnallocatedSysRegAccess
  ka_steps_no_unfold
end KAAuto.ArmFull.Functions

end IsaWitness.Std.UserView.Decode
end
