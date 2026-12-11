/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite08
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite09
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite10
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite11
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedWrite12

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### `SailME Unit` lifting (`KeepsSysEl0ME`) and `AArch64_UnallocatedSysRegAccess` (write) -/

def KeepsSysEl0ME {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok (.ok _) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inr _)) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

def KeepsSysEl0MERead {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok (.ok _) t => t.regs = s.regs
    | .ok (.error (.inr _)) t => t.regs = s.regs
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

theorem kse_sailME_run {m : SailME Unit Unit} (h : KeepsSysEl0ME m) : KeepsSysEl0 (SailME.run m) := by
  intro s ctx
  have h1 := h s ctx
  unfold SailME.run PreSail.PreSailME.run
  simp only [bind, EStateM.bind, pure, EStateM.pure, ExceptT.run]
  cases o : m s with
  | ok r t =>
    rw [o] at h1
    cases r with
    | ok a => simp only [El0UserOK]; exact h1
    | error e =>
      cases e with
      | inr a => simp only [El0UserOK]; exact h1
      | inl err =>
        simp only [throw, MonadExceptOf.throw, EStateM.throw]
        cases err <;> exact h1
  | error e t =>
    rw [o] at h1
    cases e <;> exact h1

theorem ksmer_of_ksr {α : Type} {m : SailM α} (hm : KeepsSysEl0Read m) :
    KeepsSysEl0MERead (liftM m : SailME Unit α) := by
  intro s ctx
  have h := hm s ctx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, bind, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksme_of_kse {α : Type} {m : SailM α} (hm : KeepsSysEl0 m) :
    KeepsSysEl0ME (liftM m : SailME Unit α) := by
  intro s ctx
  have h := hm s ctx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map, bind, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

private theorem bind_noOk_right {α β : Type} {m : SailM α} {k : α → SailM β}
    (hk : ∀ a s v t, k a s ≠ .ok v t) : ∀ s v t, (m >>= k) s ≠ .ok v t := by
  intro s v t h
  simp only [bind, EStateM.bind] at h
  cases o : m s with
  | ok a u => rw [o] at h; exact hk a u v t h
  | error e u => rw [o] at h; cases h

theorem systemAccessTrap_noOk (target : BitVec 2) (ec : Int) :
    ∀ s v t, AArch64_SystemAccessTrap target ec s ≠ .ok v t := by
  unfold AArch64_SystemAccessTrap
  refine bind_noOk_right fun _ => bind_noOk_right fun _ => bind_noOk_right fun _ =>
    bind_noOk_right fun _ => bind_noOk_right fun _ => ?_
  exact takeException_noOk target _ _ _

theorem ksr_trap (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsSysEl0Read (AArch64_SystemAccessTrap target ec) := by
  intro s ctx
  have h := kse_trap target ec ht hec s ctx
  cases o : AArch64_SystemAccessTrap target ec s with
  | ok a t => exact absurd o (systemAccessTrap_noOk target ec s a t)
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksmer_pure {α : Type} (a : α) : KeepsSysEl0MERead (pure a : SailME Unit α) := fun _ _ => rfl
theorem ksme_pure {α : Type} (a : α) : KeepsSysEl0ME (pure a : SailME Unit α) := fun _ ctx => ⟨ctx.el0, ctx.a64⟩
theorem ksme_throw {α : Type} : KeepsSysEl0ME (SailME.throw () : SailME Unit α) := fun _ ctx => ⟨ctx.el0, ctx.a64⟩
theorem ksme_throwUndef {α : Type} : KeepsSysEl0ME (sailThrow (.Error_Undefined ()) : SailME Unit α) :=
  fun _ _ => Or.inl rfl

theorem ksmer_bind {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0MERead m) (hk : ∀ a, KeepsSysEl0MERead (k a)) : KeepsSysEl0MERead (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h1
      | inl err => cases err <;> exact h1
    | ok a =>
      dsimp only
      have h2 := hk a t (h1.symm ▸ ctx)
      cases o2 : k a t with
      | ok r2 u =>
        rw [o2] at h2
        cases r2 with
        | ok _ => exact h2.trans h1
        | error e2 => cases e2 with
          | inr _ => exact h2.trans h1
          | inl err => cases err <;> exact h2
      | error e u => rw [o2] at h2; cases e <;> exact h2
  | error e t => rw [o] at h1; cases e <;> exact h1

theorem ksmer_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysEl0MERead a) (hb : ¬ c → KeepsSysEl0MERead b) : KeepsSysEl0MERead (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksme_bind_read {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0MERead m) (hk : ∀ a, KeepsSysEl0ME (k a)) : KeepsSysEl0ME (m >>= k) := by
  intro s ctx
  have h1 := hm s ctx
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h1; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact ⟨h1 ▸ ctx.el0, h1 ▸ ctx.a64⟩
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact hk a t (h1.symm ▸ ctx)
  | error e t => rw [o] at h1; cases e <;> exact h1

theorem ksme_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysEl0ME a) (hb : ¬ c → KeepsSysEl0ME b) : KeepsSysEl0ME (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksme_bind_throwUndef {α β : Type} {m : SailME Unit α} (hm : KeepsSysEl0ME m) :
    KeepsSysEl0ME (m >>= fun _ => (sailThrow (.Error_Undefined ()) : SailME Unit β)) := by
  intro s ctx
  have h := hm s ctx
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact h
      | inl err => cases err <;> exact h
    | ok _ => dsimp only; exact Or.inl rfl
  | error e t => rw [o] at h; cases e <;> exact h

theorem ku_write_gpr (n : Nat) (v : BitVec 64) (hn : n ≤ 30) :
    KeepsEl0User (write_gpr n v) := by
  unfold write_gpr
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ =>
    exact ku_writeReg_nonPstate _ _ (fun _ => rfl)
  | _ + 31, h => omega

theorem ku_x_set (n : Int) (w : Nat) (v : BitVec w) (hn0 : 0 ≤ n) (hn31 : n ≤ 31)
    (hw : w = 32 ∨ w = 64) : KeepsEl0User (X_set n w v) := by
  unfold X_set set_R
  have h1 : ((n ≥b 0) && (n ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hn0, hn31⟩
  have h2 : ((w == 32) || (w == 64)) = true := by
    rcases hw with rfl | rfl <;> decide
  refine ku_bind (kr_to_ku (kr_assert _ _ h1)) fun _ =>
    ku_bind (kr_to_ku (kr_assert _ _ h2)) fun _ =>
    ku_ite (fun hne => ku_write_gpr _ _ (by
      have hne' : n ≠ 31 := by
        intro heq; subst heq; exact absurd hne (by decide)
      unfold Sail.Int.toNatChecked
      simp only [ite_eq_left hn0]
      omega))
      (fun _ => ku_pure ())

theorem ksme_bind_user_throw {α β : Type} {m : SailM α} (hm : KeepsEl0User m) :
    KeepsSysEl0ME (liftM m >>= fun _ => (SailME.throw () : SailME Unit β)) := by
  intro s ctx
  have h := hm s ctx.el0 ctx.a64
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, SailME.throw, PreSail.PreSailME.throw]
  cases o : m s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksme_bind_ite {α β : Type} {c : Prop} [Decidable c] {a b : SailME Unit α} {k : α → SailME Unit β}
    (ha : c → KeepsSysEl0ME (a >>= k)) (hb : ¬ c → KeepsSysEl0ME (b >>= k)) :
    KeepsSysEl0ME ((if c then a else b) >>= k) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksme_bind_user_throw_cont {α β γ : Type} {m : SailM α} (hm : KeepsEl0User m) (k : β → SailME Unit γ) :
    KeepsSysEl0ME ((liftM m >>= fun _ => (SailME.throw () : SailME Unit β)) >>= k) := by
  intro s ctx
  have h := hm s ctx.el0 ctx.a64
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
    bind, ExceptT.bind, ExceptT.bindCont, EStateM.bind, pure, EStateM.pure, SailME.throw, PreSail.PreSailME.throw]
  cases o : m s with
  | ok a t => rw [o] at h; exact h
  | error e t => rw [o] at h; cases e <;> exact h

theorem ksme_bind_assoc {α β γ : Type} {m : SailME Unit α} {f : α → SailME Unit β} {g : β → SailME Unit γ}
    (h : KeepsSysEl0ME (m >>= fun a => f a >>= g)) : KeepsSysEl0ME ((m >>= f) >>= g) := by
  simpa only [bind_assoc] using h

theorem ksme_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (hc : ¬ c) (hb : KeepsSysEl0ME b) : KeepsSysEl0ME (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem kr_elUsingAArch32_EL2 : KeepsEl0Read (ELUsingAArch32 EL2) := by
  intro s _ _; rw [Regime.elUsing_run EL2 s (by decide)]; exact Regime.elUsing_regs EL2 s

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
      | kr_step_no_unfold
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

macro "ksmer_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ksmer_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ksmer_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact ksmer_pure _)
  | (apply ksmer_of_ksr; ksr_leaf)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_elUsingAArch32_EL2)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_isInHost)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_haveFeatTIDCP1)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_haveFGTExt)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_impdef_bool_rcs)
  | (apply ksmer_of_ksr; exact ksr_of_kr kr_impdef_bool_tid3)
  | (apply ksmer_of_ksr; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
      exact ksr_trap _ _ (by decide) (by decide)))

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
      | inr _ => exact ⟨h1 ▸ ctx.el0, h1 ▸ ctx.a64⟩
      | inl err => cases err <;> exact h1
    | ok _ => dsimp only; exact hk t (h1.symm ▸ ctx)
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
        | (refine ksme_bind_read ?_ (fun _ => ?_); focus ((repeat' ksmer_step_no_unfold); done))
        | (refine ksme_bind_user_throw_cont (ku_x_set _ _ _ ht0 ht31 (Or.inr rfl)) _)
        | (refine ksme_bind_user_throw (ku_x_set _ _ _ ht0 ht31 (Or.inr rfl)))
        | (refine ksme_bind_ite (fun _ => ?_) (fun _ => ?_))
        | (refine ksme_bind_throwUndef ?_)
        | (refine ksme_bind_assoc ?_))
    | (ev_head ite; refine ksme_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_head Pure.pure; exact ksme_pure _)
    | (ev_head ArmFull.sailThrow; exact ksme_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.sailThrow; exact kse_throwUndef)
    | (apply ksme_of_kse; ev_head ArmFull.Functions.AArch64_SystemAccessTrap;
        exact kse_trap _ _ (by decide) (by decide)))

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 el op0 op1 CRn op2 CRm t) := by
  unfold AMCR_EL0_SysRegWrite_6a9019dd97aa8af1
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 el op0 op1 CRn op2 CRm t) := by
  unfold AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab el op0 op1 CRn op2 CRm t) := by
  unfold AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 el op0 op1 CRn op2 CRm t) := by
  unfold AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04
  repeat' (first | ks_step_no_unfold | split)

private theorem kse_S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 el op0 op1 CRn op2 CRm t) := by
  unfold S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52
  repeat' (first | ks_step_no_unfold | split)

theorem kseg_sysRegWrite_seg6 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0Seg (AArch64_AutoGen_SysRegWrite__seg6 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg6
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_0923dbc89132e313_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_c10f27e36cfd4438_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMEVCNTVOFF0_EL2_SysRegWrite_f6918a05ffc46bd6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCR_EL0_SysRegWrite_6a9019dd97aa8af1 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_f1ccc2e130743f64 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_715140b6e1ae357e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_894c1ceeabf341e5 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_1a046ba7336f9e16 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_386268cd3029fb99 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_2ba85b85b5072821 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_028cfcaff48c5d3b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_18b1c0f6609cfc70 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_fe51081bae489e73 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_55f6fd2dd91b0e50 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_e78a33d39c6749cb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_21fc3e4e66b7bf2e el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_a4b7dbcc8064b06d el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_e7b42f6640c3913b el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_bcd39cd29daf1662 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVCNTVOFF1_EL2_SysRegWrite_c6e6c9e8e68d2fab el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.AMUSERENR_EL0_SysRegWrite_048ed8e6dc551988_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04 el op0 op1 CRn op2 CRm t ht0 ht31)) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBPTR_EL1_SysRegWrite_2410b0966d5ddbf7_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSFCR_EL1_SysRegWrite_a5237420ae2ed681_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSIRR_EL1_SysRegWrite_abca87d9ccb14a13_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSICR_EL1_SysRegWrite_de6d86a26e6231b5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSDSFR_EL1_SysRegWrite_901911a3c277ed48_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSEVFR_EL1_SysRegWrite_6c21e3dccd48ac4c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBLIMITR_EL1_SysRegWrite_9f8902df06f4b415_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMBSR_EL1_SysRegWrite_0ff3921bb4e54efe_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL2_SysRegWrite_7385521905c06717_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL2_SysRegWrite_f1e32220b80ae0a4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSCR_EL1_SysRegWrite_fdb38cc2774305af_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSNEVFR_EL1_SysRegWrite_0f72514b1c6d06c6_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.PMSLATFR_EL1_SysRegWrite_6af1adf09fbb97a5_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VDISR_EL2_SysRegWrite_d4de228de4dce7ee_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VDISR_EL2_SysRegWrite_22757a602e967277_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXADDR_EL1_SysRegWrite_279c161c3f15ad75_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC0_EL1_SysRegWrite_58590d278dd5aa2a_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXPFGCDN_EL1_SysRegWrite_0c8c2a0a68bbf725_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERRSELR_EL1_SysRegWrite_91762c9f88299554_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC1_EL1_SysRegWrite_93405d7656da2145_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXCTLR_EL1_SysRegWrite_906c95adeb6439bf_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXSTATUS_EL1_SysRegWrite_1a78a129cb7959a2_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC3_EL1_SysRegWrite_cdfbf138332e928b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXMISC2_EL1_SysRegWrite_f9de127bf1e8564c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.VSESR_EL2_SysRegWrite_9e724bce6c5a8288_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.ERXPFGCTL_EL1_SysRegWrite_19ab79f4cbeee79c_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL2_SysRegWrite_0f11184bdbd7fffd_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL2_SysRegWrite_df7df73141024675_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBSRCINJ_EL1_SysRegWrite_68622081934254f0_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBTS_EL1_SysRegWrite_377bbfb5528b4be3_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBFCR_EL1_SysRegWrite_feda6cd6c387772e_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBINFINJ_EL1_SysRegWrite_9211713f1bfc2916_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBCR_EL1_SysRegWrite_bacf32e45cccac33_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.BRBTGTINJ_EL1_SysRegWrite_3fc8f3855af3c754_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL3_SysRegWrite_2c3789955c87eb01_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL1_SysRegWrite_f94f037e4dc25b54_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL1_SysRegWrite_12e427956c7e46df_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  refine kseg_ite (fun _ => kseg_handler (kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL1_SysRegWrite_59dd068f82662ce4_el0 el op0 op1 CRn op2 CRm t))) fun _ => ?_
  exact kseg_pure_true

theorem kse_sysRegWrite_seg7 (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hop0 : op0 = 2#2 ∨ op0 = 3#2) (ht0 : 0 ≤ t) (ht31 : t ≤ 31) :
    KeepsSysEl0 (AArch64_AutoGen_SysRegWrite__seg7 el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite__seg7
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL1_SysRegWrite_f74f83dd6c534093_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL2_SysRegWrite_f0fb2104021e0393_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCR_EL2_SysRegWrite_69ee046b6f0cd4a2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSCRE0_EL1_SysRegWrite_23a06c4b91079e78_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.GCSPR_EL0_SysRegWrite_5641ca6b298c3087_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.PAR_EL1_SysRegWrite_0aa8c34fdfcc39e2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.RCWSMASK_EL1_SysRegWrite_ac52083fadb4f430_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL1_SysRegWrite_949dc27ace2a7dbe_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL1_SysRegWrite_4d156e352c93f29e_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL2_SysRegWrite_6f2504a3aff125cc_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL2_SysRegWrite_4eaec85b078ecd3b_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.VTTBR_EL2_SysRegWrite_e5049cda9fc04134_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR0_EL1_SysRegWrite_1418275ded3dcceb_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_S3_op1_Cn_Cm_op2_SysRegWrite_7b9e3d26ebc2fd52 el op0 op1 CRn op2 CRm t ht0 ht31) fun hnot_s3 => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.RCWMASK_EL1_SysRegWrite_41a34d24e689c9c2_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_ite (fun _ => kse_of_el0_undef (SystemEl0Undefined.TTBR1_EL2_SysRegWrite_2b203badd6cd49c7_el0 el op0 op1 CRn op2 CRm t)) fun _ => ?_
  refine kse_unallocatedSysRegAccess_write op0 op1 CRn op2 CRm t ht0 ht31 ?_
  intro ⟨ho, hc⟩
  have ho3 : op0 = 3#2 := by rcases hop0 with h | h <;> rcases ho with h' | h' <;> first | exact h | exact h' | (subst h; exact absurd h' (by decide))
  apply hnot_s3
  rcases hc with hc | hc <;> (subst ho3; subst hc; decide)

end IsaWitness.Std.UserView.Decode
end
