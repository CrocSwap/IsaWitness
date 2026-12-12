/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import IsaWitness.Std.Arch.Shadow.DebugLimit

public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTacticDbg
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTacticBase
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTacticDbg
public section

/-! Family-agnostic EL0 system-register execution context (`SysEl0Ctx`), PMU/Debug helper lemmas,
and the O(n) join-point closure tactic `ks_step_no_unfold_v2` for `KeepsSysEl0`. -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Shadow

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false
/-! ### O(n) join-point tactic `ks_step_no_unfold_v2` for `KeepsSysEl0` -/

elab "ev_ks_read_pstate_bind_v2" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsSysEl0 do failure
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let args := m.getAppArgs
  let some lhs := args[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure
  evalTactic (← `(tactic| refine kse_bind_readPstate (fun _ _ _ => ?_)))

elab "ks_prune_ite_v2" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``ite do failure
  let some cond := m.getAppArgs[1]? | failure
  let hasEL := (cond.find? fun e =>
    e.isConstOf ``ArmFull.Functions.EL0 || e.isConstOf ``ArmFull.Functions.EL1 ||
    e.isConstOf ``ArmFull.Functions.EL2 || e.isConstOf ``ArmFull.Functions.EL3 ||
    e.isConstOf ``ArmFull.ProcState.EL).isSome
  if hasEL then
    evalTactic (← `(tactic| first
      | (apply kse_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply kse_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ku_ite_true; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (apply ku_ite_false; (simp only [EL0, EL1, EL2, EL3, *]; decide))
      | (refine kse_ite (fun _ => ?_) (fun _ => ?_))
      | (refine ku_ite (fun _ => ?_) (fun _ => ?_))))
  else
    evalTactic (← `(tactic| first
      | (refine kse_ite (fun _ => ?_) (fun _ => ?_))
      | (refine ku_ite (fun _ => ?_) (fun _ => ?_))))

macro "ksr_leaf_v2" : tactic => `(tactic| first
  | (ev_head ArmFull.readReg; exact ksr_of_kr (kr_readReg _))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ksr_of_kr (kr_readReg _))
  | (ev_head Pure.pure; exact ksr_of_kr (kr_pure _))
  | (ev_head ArmFull.occLabel; exact ksr_of_kr (kr_occLabel _))
  | (ev_head ArmFull.undefined_bitvector_at; exact ksr_of_kr (kr_undef_bv _ _))
  | (ev_head ArmFull.undefined_int_at; exact ksr_of_kr (kr_undef_int _))
  | (ev_head ArmFull.undefined_bool_at; exact ksr_of_kr (kr_undef_bool _))
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact ksr_of_kr (kr_isFeatureImplemented _))
  | (ev_head ArmFull.Functions.HaveEL; exact ksr_of_kr (kr_haveEL _))
  | (ev_head ArmFull.Functions.HaveAArch32EL; exact ksr_of_kr (kr_haveAArch32EL _))
  | (ev_head ArmFull.Functions.EDSCR_read; exact ksr_of_kr kr_edscr_read)
  | (ev_head ArmFull.Functions.Halted; exact ksr_of_kr kr_halted)
  | (ev_head ArmFull.Functions.EL2Enabled; exact ksr_of_kr kr_el2Enabled)
  | (ev_head ArmFull.Functions.IsHighestEL; exact ksr_of_kr (kr_isHighestEL _))
  | (ev_head ArmFull.Functions.IsCurrentSecurityState; exact ksr_isCurrentSecurityState _)
  | (ev_head ArmFull.Functions.ICC_SRE_EL1_read; exact ksr_icc_sre_el1_read)
  | (ev_head ArmFull.Functions.MPAM3_EL3_read; exact ksr_of_kr kr_mpam3_el3_read)
  | (ev_head ArmFull.Functions.PhysicalCountInt; exact ksr_of_kr kr_physicalCountInt)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field; exact ksr_of_kr kr_spmaccessr_el1)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field; exact ksr_of_kr kr_spmaccessr_el2)
  | (ev_head ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field; exact ksr_of_kr kr_spmaccessr_el3)
  | (ev_head ArmFull.Functions.IsG1ActivityMonitorImplemented; exact ksr_of_kr (kr_isG1AM _ (by omega) (by omega)))
  | (ev_head ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented; exact ksr_of_kr (kr_isG1AMOffset _ (by omega) (by omega)))
  | (ev_head ArmFull.Functions.X_read; exact ksr_of_kr (kr_x_read _ _ (by omega) (by omega) (by decide)))
  | (ev_head ArmFull.Functions.AArch64_ImpDefSysRegWrite; exact ksr_of_kr (kr_impdef_sysRegWrite _ _ _ _ _ _))
  | (ev_head ArmFull.Functions.AArch64_GetNumEventCountersAccessible; exact ksr_getNumEventCountersAccessible)
  | (ev_head ArmFull.Functions.__IMPDEF_boolean;
      first | (with_reducible exact ksr_of_kr kr_impdef_bool_am_fixed) | (with_reducible exact ksr_of_kr kr_impdef_bool_el3_sdd)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_tdosa2) | (with_reducible exact ksr_of_kr kr_impdef_bool_tdosa3)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_fpscr) | (with_reducible exact ksr_of_kr kr_impdef_bool_read)
            | exact ksr_of_kr (fun _ _ _ => rfl)))

elab "ev_ku_read_pstate_bind_v2" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.getAppFn.isConstOf ``KeepsEl0User do failure
  let some m := t.getAppArgs.back? | failure
  let m := m.consumeMData
  unless m.getAppFn.isConstOf ``Bind.bind do failure
  let args := m.getAppArgs
  let some lhs := args[4]? | failure
  let lhs := lhs.consumeMData
  let lhsFn := lhs.getAppFn.consumeMData
  unless lhsFn.isConstOf ``ArmFull.readReg || lhsFn.isConstOf ``Sail.ConcurrencyInterfaceV1.PreSail.readReg do failure
  unless lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf ``ArmFull.Register.PSTATE) do failure
  evalTactic (← `(tactic| refine ku_bind_readPstate (fun _ _ _ => ?_)))

theorem ku_writeReg_pstate (p : ProcState) (h0 : p.EL = 0#2) (hn : p.nRW = 0#1) :
    KeepsEl0User (writeReg Register.PSTATE p) := by
  intro s _ _
  simp only [writeReg, PreSail.writeReg_apply, El0UserOK]
  exact ⟨h0, hn⟩

macro "ku_leaf_v2" : tactic => `(tactic| first
  | (ev_head ArmFull.writeReg; first
      | exact ku_writeReg_nonPstate _ _ (fun _ => rfl)
      | exact ku_writeReg_pstate _ (by dsimp only; assumption) (by dsimp only; assumption))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; first
      | exact ku_writeReg_nonPstate _ _ (fun _ => rfl)
      | exact ku_writeReg_pstate _ (by dsimp only; assumption) (by dsimp only; assumption))
  | (ev_head ArmFull.Functions.AMEVCNTR0_EL0_set; exact ku_amevcntr0_set _ _)
  | (ev_head ArmFull.Functions.__set_CNTHPS_CTL_EL2; exact ku_set_CNTHPS_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHP_CTL_EL2; exact ku_set_CNTHP_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHVS_CTL_EL2; exact ku_set_CNTHVS_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTHV_CTL_EL2; exact ku_set_CNTHV_CTL_EL2 _)
  | (ev_head ArmFull.Functions.__set_CNTP_CTL_EL0; exact ku_set_CNTP_CTL_EL0 _)
  | (ev_head ArmFull.Functions.__set_CNTV_CTL_EL0; exact ku_set_CNTV_CTL_EL0 _)
  | (ev_head ArmFull.Functions.__set_FPCR; exact ku_set_FPCR _)
  | (ev_head ArmFull.Functions.__set_PMCR_EL0; exact ku_set_PMCR_EL0 _)
  | (ev_head ArmFull.Functions.DBGDTR_EL0_write; exact ku_dbgdtr_el0_write _)
  | (ev_head ArmFull.Functions.SetPSTATE_SVCR; exact ku_setPSTATE_SVCR _))

macro "ksr_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksr_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksr_ite (fun _ => ?_) (fun _ => ?_))
  | ksr_leaf_v2)

macro "ksd_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksd_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksd_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head ArmFull.Functions.EffectiveMDSELR_EL1_BANK; exact ksd_effectiveMDSELR_EL1_BANK)
  | (apply ksd_of_krt; krt_step_no_unfold_v2))

macro "ks_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_ks_read_pstate_bind_v2
  | ev_ku_read_pstate_bind_v2
  | (ev_head Bind.bind; first
      | (refine kse_bind_read ?_ (fun _ => ?_); ksr_leaf_v2)
      | (refine kse_bind_user ?_ (fun _ => ?_); ku_leaf_v2)
      | (refine kse_bind_read ?_ (fun _ => ?_); focus ((repeat' ksr_step_no_unfold_v2); done))
      | (refine kse_bind_dbg ?_ (fun _ => ?_); focus ((repeat' ksd_step_no_unfold_v2); done))
      | (refine ku_bind ?_ (fun _ => ?_); ku_leaf_v2))
  | (ev_head ite; ks_prune_ite_v2)
  | (ev_head dite; refine kse_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; first | exact kse_pure _ | exact ku_pure _)
  | (ev_head ArmFull.sailThrow; exact kse_throwUndef)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
      exact kse_trap _ _ (by decide) (by decide))
  | (apply kse_of_ksr; ksr_leaf_v2)
  | (apply kse_of_ku; ku_leaf_v2)
  | ku_leaf_v2
  | ku_step_no_unfold_v2)

/-! ### Segment chaining (`KeepsSysEl0Seg`) for `AArch64_AutoGen_SysRegWrite__seg0..6` -/


theorem kseg_pure_true : KeepsSysEl0Seg (pure true) :=
  fun _ _ => rfl

theorem kseg_ite {c : Prop} [Decidable c] {a b : SailM Bool}
    (ha : c → KeepsSysEl0Seg a) (hb : ¬ c → KeepsSysEl0Seg b) :
    KeepsSysEl0Seg (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kseg_handler {m : SailM Unit} (hm : KeepsSysEl0 m) :
    KeepsSysEl0Seg (do m; pure false) := by
  intro s ctx
  have h := hm s ctx
  cases o : m s with
  | ok a t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o, pure, EStateM.pure]
    exact h
  | error e t =>
    rw [o] at h
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h

theorem kse_chain_seg {seg : SailM Bool} {rest : SailM Unit}
    (hseg : KeepsSysEl0Seg seg) (hrest : KeepsSysEl0 rest) :
    KeepsSysEl0 (do let b ← seg; if b then rest else pure ()) := by
  intro s ctx
  have h1 := hseg s ctx
  cases o : seg s with
  | ok b t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases b with
    | true =>
      simp only [ite_true]
      exact El0UserOK.of_same h1 (hrest t (SysEl0Ctx.of_same h1 ctx))
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure, El0UserOK]
      exact h1
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

end IsaWitness.Std.UserView.Decode.V2
end

