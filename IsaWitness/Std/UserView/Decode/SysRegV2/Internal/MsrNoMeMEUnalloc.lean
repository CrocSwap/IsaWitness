/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeME
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeMELeaves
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

private theorem ksmer_and_false {m : SailME Unit Bool} (hm : KeepsSysEl0MERead m)
    {k : Bool → SailME Unit Unit} (hk : KeepsSysEl0ME (k false)) :
    KeepsSysEl0ME ((m >>= fun _ => pure false) >>= k) := by
  intro s ctx
  have h1 := hm s ctx
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact ⟨h1.regs ▸ ctx.el0, h1.regs ▸ ctx.a64⟩
      | inl err => cases err <;> exact h1
    | ok _ => dsimp only; exact ksme_res_of_same h1 _ (hk t (SysEl0Ctx.of_same h1 ctx))
  | error e t => rw [o] at h1; cases e <;> exact h1

theorem kse_unallocatedSysRegAccess_write (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31)
    (hnot_rcs : ¬ ((op0 = 1#2 ∨ op0 = 3#2) ∧ (CRn = 11#4 ∨ CRn = 15#4))) :
    KeepsSysEl0 (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm false t) := by
  have hrcs_false : (((((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b01#2) ||
      ((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b11#2)) &&
      (((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1011#4) ||
      ((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1111#4))) : Bool) = false := by
    have hslice2 : ∀ x : BitVec 2, Sail.BitVec.castWidth (m := 2) (BitVec.slice x 0 2) = x := by decide
    have hslice4 : ∀ x : BitVec 4, Sail.BitVec.castWidth (m := 4) (BitVec.slice x 0 4) = x := by decide
    rw [hslice2 op0, hslice4 CRn]
    by_cases h1 : op0 = 1#2 <;> by_cases h3 : op0 = 3#2 <;> by_cases hc11 : CRn = 11#4 <;> by_cases hc15 : CRn = 15#4
    · exact absurd ⟨Or.inl h1, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inl h1, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inl h1, Or.inr hc15⟩ hnot_rcs
    · simp [beq_false_of_ne hc11, beq_false_of_ne hc15]
    · exact absurd ⟨Or.inl h1, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inl h1, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inl h1, Or.inr hc15⟩ hnot_rcs
    · simp [beq_false_of_ne hc11, beq_false_of_ne hc15]
    · exact absurd ⟨Or.inr h3, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inr h3, Or.inl hc11⟩ hnot_rcs
    · exact absurd ⟨Or.inr h3, Or.inr hc15⟩ hnot_rcs
    · simp [beq_false_of_ne hc11, beq_false_of_ne hc15]
    · simp [beq_false_of_ne h1, beq_false_of_ne h3]
    · simp [beq_false_of_ne h1, beq_false_of_ne h3]
    · simp [beq_false_of_ne h1, beq_false_of_ne h3]
    · simp [beq_false_of_ne h1, beq_false_of_ne h3]
  unfold AArch64_UnallocatedSysRegAccess
  refine kse_sailME_run ?_
  simp only [Bool.and_false, Bool.false_eq_true, ite_false, hrcs_false, pure_bind]
  repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | (ev_head Bind.bind; first
        | (refine ksme_bind_read ?_ (fun _ => ?_); focus ((repeat' ksmer_step_no_unfold_v2); done))
        | (refine ksme_bind_user_throw_cont (ku_x_set _ _ _ ht0 ht31 (Or.inr rfl)) _)
        | (refine ksme_bind_user_throw (ku_x_set _ _ _ ht0 ht31 (Or.inr rfl)))
        | (refine ksme_bind_ite (fun _ => ?_) (fun _ => ?_))
        | (refine ksme_bind_throwUndef ?_; focus ((repeat' ksmer_step_no_unfold_v2); done))
        | (refine ksme_bind_assoc ?_))
    | (ev_head ite; refine ksme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact ksme_pure _)
    | (ev_head ArmFull.sailThrow; exact ksme_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.sailThrow; exact kse_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
        exact kse_trap _ _ (by decide) (by decide)))

end IsaWitness.Std.UserView.Decode.V2
end
