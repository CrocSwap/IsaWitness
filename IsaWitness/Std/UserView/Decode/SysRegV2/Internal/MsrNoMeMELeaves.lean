/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem kr_elUsingAArch32_EL2 : KeepsEl0Read (ELUsingAArch32 EL2) := by
  intro s _ _; rw [Regime.elUsing_run EL2 s (by decide)]
  exact sameRMT_of (Regime.elUsing_regs EL2 s) (Regime.elUsing_mem EL2 s) (Regime.elUsing_tags EL2 s)

theorem kr_isInHost : KeepsEl0Read (IsInHost ()) := by
  intro s h0 hn
  unfold IsInHost
  rw [Regime.bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s from rfl)]
  rw [h0]
  have h : KeepsEl0Read (ELIsInHost 0#2) := by
    unfold ELIsInHost HaveVirtHostExt
    simp only [EL0, EL1, EL2, EL3, show (0#2 == 3#2) = false from rfl,
      show (0#2 == 2#2) = false from rfl, show (0#2 == 1#2) = false from rfl,
      show (0#2 == 0#2) = true from rfl, Bool.false_eq_true, ite_false, ite_true]
    repeat' (first
      | kr_step_no_unfold_v2
      | (ev_head ArmFull.Functions.ELUsingAArch32; exact kr_elUsingAArch32_EL2)
      | (ev_head ArmFull.Functions.EL2Enabled; exact kr_el2Enabled))
  exact h s h0 hn

theorem kr_haveFeatTIDCP1 : KeepsEl0Read (HaveFeatTIDCP1 ()) := by
  unfold HaveFeatTIDCP1; exact kr_isFeatureImplemented _

theorem kr_haveFGTExt : KeepsEl0Read (HaveFGTExt ()) := by
  unfold HaveFGTExt; exact kr_isFeatureImplemented _

theorem kr_impdef_bool_rcs : KeepsEl0Read (__IMPDEF_boolean "Reserved Control Space EL0 Trapped") := by
  have h : __IMPDEF_boolean "Reserved Control Space EL0 Trapped" = pure true := by
    unfold __IMPDEF_boolean ImpDefBool; rfl
  rw [h]; exact kr_pure _

theorem kr_impdef_bool_tid3 : KeepsEl0Read (__IMPDEF_boolean "Unallocated encodings trapped by HCR_EL2.TID3") := by
  have h : __IMPDEF_boolean "Unallocated encodings trapped by HCR_EL2.TID3" = pure true := by
    unfold __IMPDEF_boolean ImpDefBool; rfl
  rw [h]; exact kr_pure _

macro "ksmer_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksmer_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksmer_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact ksmer_pure _)
  | (apply ksmer_of_ksr; ksr_leaf_v2)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_elUsingAArch32_EL2)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_isInHost)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_haveFeatTIDCP1)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_haveFGTExt)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_impdef_bool_rcs)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_impdef_bool_tid3)
  | (apply ksmer_of_ksr; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
      exact ksr_trap _ _ (by decide) (by decide)))

end IsaWitness.Std.UserView.Decode.V2
end
