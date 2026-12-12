/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
public import IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenGDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import Lean

/-! # `sys_stepP`: the sys step at the census invariants (burn-5, D411 / D412)

`sys_step` (`S3SysGenProbe`) with the alternatives stated at `ExecInvW` switched to their `ExecInvP` forms
(`S3SysGenP`, `DcVa.KitBaseP`): the `Ps` heads (`g_of_psP`), the configuration queries (`cX h.1.1.1`), `okP` heads,
the EL0 `PSTATE` read (`sys_el0P`), the tested `EL2Enabled()` bind (`sys_el2_bindP`) and the system-access trap
(`DcVa.g_systemAccessTrap_anyP`, `sys_trap_sideP`). The `Pt` / `Pw` / `okT` / `okW` alternatives are dropped; the
generic alternatives are unchanged. Heads with no `P` atom yet (choose, logEvent, assert, throw, halted, EDSCR)
fail here: report them and they are added to `S3SysGenP`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

macro "sys_el0P" : tactic => `(tactic| first | exact fun _ h => el0_of_execInvP h | exact fun _ h => el0_of_execInvW h | exact fun _ h => el0_of_execW h)

set_option hygiene false in
/-- `sys_el2_bind` at `ExecInvP` (`DcVa.g_bind_el2EnabledP`). -/
macro "sys_el2_bindP" : tactic => `(tactic|
  (sys_bind_head ArmFull.Functions.EL2Enabled
   refine DcVa.g_bind_el2EnabledP (fun b hb => ?_)
   cases b
   all_goals try (exfalso; exact Bool.noConfusion ((show SimdAccess.el2At _ = true by assumption).symm.trans (show SimdAccess.el2At _ = false by assumption)))))

set_option hygiene false in
/-- Side goals of the trap head at `ExecInvP`: the class literal, the EL1 target, an EL2 target from a tested
`EL2Enabled()` in context; otherwise left open. -/
macro "sys_trap_sideP" : tactic => `(tactic| first | decide | exact (fun _ _ => Or.inl rfl) | exact (fun _ hu => Or.inr ⟨rfl, (DcVa.el2Enabled_fst_eq_startP hu).trans (by assumption)⟩) | skip)

/-- One head-directed step of the sys closure proof at the census invariants. -/
syntax "sys_stepP" : tactic
set_option maxHeartbeats 4000000 in
set_option hygiene false in
macro_rules | `(tactic| sys_stepP) => `(tactic| sys_not_blocked; sys_firstp
  | sys_le
  | (sys_side; assumption)
  | (sys_side; sys_mem)
  | (sys_side; sys_el_eq)
  | ev_beta
  | sys_zeta
  | ev_jp
  | ev_hyp
  | sys_match_reduce
  | (ev_head Pure.pure; refine g_pure _ ?_)
  | (sys_fits (ge_pure _ ?_); refine ge_pure _ ?_)
  | (sys_fits (ge_throwSME _ ?_); refine ge_throwSME _ ?_)
  | (sys_first_is HaveEL; refine g_haveEL3_bind ?_ ?_; first | exact fun _ h => haveEL3_of_execInvP h | exact fun _ h => haveEL3_of_execInvW h | exact fun _ h => haveEL3_of_execW h)
  | sys_rmw
  | sys_norm
  | (sys_ite_closed; simp only [String.reduceBEq, String.reduceEq, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte])
  | (sys_first_is HaveRME; refine g_const_bind (m := HaveRME ()) false ?_ ?_; first | exact fun _ h => cHaveRME h.1.1.1 | exact fun _ h => cHaveRME h.1.1 | exact fun _ h => cHaveRME h)
  | (sys_first_is HaveRME; refine ge_const_bind (m := HaveRME ()) false ?_ ?_; first | exact fun _ h => cHaveRME h.1.1.1 | exact fun _ h => cHaveRME h.1.1 | exact fun _ h => cHaveRME h)
  | (sys_first_is HaveAArch64; refine g_const_bind (m := HaveAArch64 ()) true ?_ ?_; first | exact fun _ h => cHaveAArch64 h.1.1.1 | exact fun _ h => cHaveAArch64 h.1.1 | exact fun _ h => cHaveAArch64 h)
  | (sys_first_is HaveAArch64; refine ge_const_bind (m := HaveAArch64 ()) true ?_ ?_; first | exact fun _ h => cHaveAArch64 h.1.1.1 | exact fun _ h => cHaveAArch64 h.1.1 | exact fun _ h => cHaveAArch64 h)
  | (sys_first_is HaveEL; refine g_const_bind (m := HaveEL EL3) true ?_ ?_; first | exact fun _ h => cHaveEL3 h.1.1.1 | exact fun _ h => cHaveEL3 h.1.1 | exact fun _ h => cHaveEL3 h)
  | (sys_first_is HaveEL; refine ge_const_bind (m := HaveEL EL3) true ?_ ?_; first | exact fun _ h => cHaveEL3 h.1.1.1 | exact fun _ h => cHaveEL3 h.1.1 | exact fun _ h => cHaveEL3 h)
  | (sys_first_is UsingAArch32; refine g_const_bind (m := UsingAArch32 ()) false ?_ ?_; first | exact fun _ h => cUsingAArch32 h.1.1.1 | exact fun _ h => cUsingAArch32 h.1.1 | exact fun _ h => cUsingAArch32 h)
  | (sys_first_is UsingAArch32; refine ge_const_bind (m := UsingAArch32 ()) false ?_ ?_; first | exact fun _ h => cUsingAArch32 h.1.1.1 | exact fun _ h => cUsingAArch32 h.1.1 | exact fun _ h => cUsingAArch32 h)
  | (sys_first_is HaveTME; refine g_const_bind (m := HaveTME ()) false ?_ ?_; first | exact fun _ h => cHaveTME h.1.1.1 | exact fun _ h => cHaveTME h.1.1 | exact fun _ h => cHaveTME h)
  | (sys_first_is HaveTME; refine ge_const_bind (m := HaveTME ()) false ?_ ?_; first | exact fun _ h => cHaveTME h.1.1.1 | exact fun _ h => cHaveTME h.1.1 | exact fun _ h => cHaveTME h)
  | g_known okP
  | sys_wr
  | (sys_fits (g_readPSTATE_bind ?_ (fun _ hEL => ?_)); refine g_readPSTATE_bind ?_ (fun _ hEL => ?_); sys_el0P)
  | (sys_fits (ge_readPSTATE_bind ?_ (fun _ hEL => ?_)); refine ge_readPSTATE_bind ?_ (fun _ hEL => ?_); sys_el0P)
  | (sys_fits (g_readPMUSERENR_bind hP (fun _ hEN hCR hER hUEN hIR => ?_)); refine g_readPMUSERENR_bind hP (fun _ hEN hCR hER hUEN hIR => ?_))
  | (sys_fits (g_of_psP ps_el2EnabledP); exact g_of_psP ps_el2EnabledP)
  | (sys_fits (g_readMDSCR_bind hS (fun _ hEnSPM => ?_)); refine g_readMDSCR_bind hS (fun _ hEnSPM => ?_))
  | (sys_first_is Halted; refine g_halted_bind ?_)
  | (sys_first_is IsFeatureImplemented; refine g_bind_feature ?_)
  | (sys_fits (g_of_psP (ps_readRegP _)); exact g_of_psP (ps_readRegP _))
  | (sys_fits (g_of_psP (ps_isFeatureImplementedP _)); exact g_of_psP (ps_isFeatureImplementedP _))
  | (sys_fits (g_of_psP (ps_occLabelP _)); exact g_of_psP (ps_occLabelP _))
  | (ev_head AArch64_SystemAccessTrap; refine DcVa.g_systemAccessTrap_anyP _ _ ?_ ?_ <;> sys_trap_sideP)
  | (ev_head PreSail.internal_pick_at; unfold PreSail.internal_pick_at)
  | (ev_head ArmFull.SailME.run; refine g_runSME ?_)
  | (sys_fits (ge_monadLift ?_); refine ge_monadLift ?_)
  | (sys_fits (ge_lift ?_); refine ge_lift ?_)
  | (sys_is_bind; refine ge_bind_same ?_ (fun _ => ?_) ?_; focus (repeat' sys_stepP; sys_only_mem))
  | (sys_is_bind; sys_is_t; refine ge_bind_post ?_ (fun _ => ?_))
  | (sys_first_is IsHighestEL; (try rw [hEL]); refine g_isHighestEL0_bind ?_)
  | sys_el2_bindP
  | (sys_is_bind; refine g_bind_same ?_ (fun _ => ?_); focus (repeat' sys_stepP; sys_only_mem))
  | (sys_is_bind; sys_is_t; refine g_bind_post ?_ (fun _ => ?_))
  | (sys_fits (g_map _ ?_); refine g_map _ ?_)
  | (sys_ite_maybe; sys_fits (g_ite_pos ?_ ?_); refine g_ite_pos ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (g_ite_neg ?_ ?_); refine g_ite_neg ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (ge_ite_pos ?_ ?_); refine ge_ite_pos ?_ ?_; sys_cond)
  | (sys_ite_maybe; sys_fits (ge_ite_neg ?_ ?_); refine ge_ite_neg ?_ ?_; sys_cond)
  | (sys_fits (g_ite _ ?_ ?_); refine g_ite_h _ (fun hc => ?_) (fun hc => ?_))
  | (sys_fits (ge_ite _ ?_ ?_); refine ge_ite _ ?_ ?_)
  | (sys_phead dite; sys_fits (g_dite _ (fun _ => ?_) (fun _ => ?_)); refine g_dite _ (fun _ => ?_) (fun _ => ?_))
  | (sys_phead dite; sys_fits (ge_dite _ (fun _ => ?_) (fun _ => ?_)); refine ge_dite _ (fun _ => ?_) (fun _ => ?_))
  | (sys_phead ForIn.forIn; sys_fits (g_forInList _ _ _ (fun _ _ => ?_) ?_); refine g_forInList _ _ _ (fun _ _ => ?_) ?_)
  | (sys_fits (g_natFix _ _ (fun _ _ _ => ?_) _); refine g_natFix _ _ (fun _ _ _ => ?_) _)
  | ev_cases
  | ev_casesOn
  | split
  | (sys_side_not; unfold liftM)
  | sys_inline
  | (rw [hEL]; sys_inline))

end IsaWitness.Std.Cycle.Proof.SysGen
