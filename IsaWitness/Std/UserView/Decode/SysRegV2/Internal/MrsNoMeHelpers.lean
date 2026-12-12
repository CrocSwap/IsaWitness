/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMEUnalloc

public section

/-! Family-agnostic EL0 system-register read helpers and `ks_mrs_step_v2` tactic
extending `MsrNoMeTactic` for `AArch64_AutoGen_SysRegRead` segments and `AArch64_SysRegRead`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem kr_impdef_bool_id_aa64isar2 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64ISAR2_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64mmfr2 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64MMFR2_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64mmfr3 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64MMFR3_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64mmfr4 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64MMFR4_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64pfr2 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64PFR2_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64smfr0 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64SMFR0_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_aa64zfr0 : KeepsEl0Read (__IMPDEF_boolean "ID_AA64ZFR0_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_dfr1 : KeepsEl0Read (__IMPDEF_boolean "ID_DFR1_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_isar6 : KeepsEl0Read (__IMPDEF_boolean "ID_ISAR6_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_mmfr4 : KeepsEl0Read (__IMPDEF_boolean "ID_MMFR4_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_mmfr5 : KeepsEl0Read (__IMPDEF_boolean "ID_MMFR5_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_id_pfr2 : KeepsEl0Read (__IMPDEF_boolean "ID_PFR2_EL1 trapped by HCR_EL2.TID3") := fun _ _ _ => rfl
theorem kr_impdef_bool_rcs_el0 : KeepsEl0Read (__IMPDEF_boolean "Reserved Control Space EL0 Trapped") := fun _ _ _ => rfl

theorem kr_amevcntr0_el0_read (n : Nat) : KeepsEl0Read (AMEVCNTR0_EL0_read n) := by
  unfold AMEVCNTR0_EL0_read
  repeat' kr_step_no_unfold_v2

theorem kr_unknown_bits (n : Nat) : KeepsEl0Read (__UNKNOWN_bits n) := by
  unfold __UNKNOWN_bits
  exact kr_bind (kr_occLabel _) fun _ => kr_map _ (kr_undef_bv _ _)

theorem kr_constrainUnpredictableBool (w : Unpredictable) :
    KeepsEl0Read (ConstrainUnpredictableBool w) := by
  unfold ConstrainUnpredictableBool
  exact kr_bind (kr_occLabel _) fun _ => kr_undef_bool _

theorem kr_impdef_sysRegRead (op0 : BitVec 2) (op1 : BitVec 3) (CRn CRm : BitVec 4) (op2 : BitVec 3) (t : Int) :
    KeepsEl0Read (AArch64_ImpDefSysRegRead op0 op1 CRn CRm op2 t) := by
  unfold AArch64_ImpDefSysRegRead
  exact kr_throwUndef

theorem kr_dbgdtr_el0_read__1 : KeepsEl0Read (DBGDTR_EL0_read__1 ()) := by
  unfold DBGDTR_EL0_read__1
  repeat' (first
    | kr_step_no_unfold_v2
    | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact kr_impdef_bool_read))

macro "ksr_mrs_leaf_v2" : tactic => `(tactic| first
  | (ev_head ArmFull.Functions.__IMPDEF_boolean;
      first | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64isar2)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64mmfr2)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64mmfr3)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64mmfr4)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64pfr2)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64smfr0)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_aa64zfr0)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_dfr1)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_isar6)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_mmfr4)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_mmfr5)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_id_pfr2)
            | (with_reducible exact ksr_of_kr kr_impdef_bool_rcs_el0))
  | ksr_leaf_v2
  | (ev_head ArmFull.Functions.AMEVCNTR0_EL0_read; exact ksr_of_kr (kr_amevcntr0_el0_read _))
  | (ev_head ArmFull.Functions.__UNKNOWN_bits; exact ksr_of_kr (kr_unknown_bits _))
  | (ev_head ArmFull.Functions.ConstrainUnpredictableBool; exact ksr_of_kr (kr_constrainUnpredictableBool _))
  | (ev_head ArmFull.Functions.AArch64_ImpDefSysRegRead; exact ksr_of_kr (kr_impdef_sysRegRead _ _ _ _ _ _))
  | (ev_head ArmFull.Functions.DBGDTR_EL0_read__1; exact ksr_of_kr kr_dbgdtr_el0_read__1))


macro "ksr_mrs_step_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksr_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksr_ite (fun _ => ?_) (fun _ => ?_))
  | ksr_mrs_leaf_v2)

macro "ku_mrs_leaf_v2" : tactic => `(tactic| first
  | ku_leaf_v2
  | (ev_head ArmFull.Functions.X_set; exact ku_x_set _ _ _ (by omega) (by omega) (by decide)))

macro "ks_mrs_step_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_ks_read_pstate_bind_v2
  | ev_ku_read_pstate_bind_v2
  | (ev_head Bind.bind; first
      | (refine kse_bind_read ?_ (fun _ => ?_); ksr_mrs_leaf_v2)
      | (refine kse_bind_user ?_ (fun _ => ?_); ku_mrs_leaf_v2)
      | (refine kse_bind_read ?_ (fun _ => ?_); focus ((repeat' ksr_mrs_step_v2); done))
      | (refine kse_bind_dbg ?_ (fun _ => ?_); focus ((repeat' ksd_step_no_unfold_v2); done))
      | (refine ku_bind ?_ (fun _ => ?_); ku_mrs_leaf_v2))
  | (ev_head ite; ks_prune_ite_v2)
  | (ev_head dite; refine kse_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; first | exact kse_pure _ | exact ku_pure _)
  | (ev_head ArmFull.sailThrow; exact kse_throwUndef)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
      exact kse_trap _ _ (by decide) (by decide))
  | (apply kse_of_ksr; ksr_mrs_leaf_v2)
  | (apply kse_of_ku; ku_mrs_leaf_v2)
  | ku_mrs_leaf_v2
  | ks_step_no_unfold_v2)

end IsaWitness.Std.UserView.Decode.V2
end
