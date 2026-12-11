/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSelectors
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.El0User
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeWrapper
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsNoMeSelectors
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead14
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead15
import IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemEl0UndefinedRead16

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private def KeepsSysEl0NoOkME {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok (.ok _) _ => False
    | .ok (.error (.inr _)) _ => False
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private def KeepsSysEl0MEReadNT {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s.regs →
    match m s with
    | .ok (.ok _) t => t.regs = s.regs
    | .ok (.error (.inr _)) _ => False
    | .ok (.error (.inl (.User e))) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

private theorem ksno_sailME_run {m : SailME Unit Unit} (h : KeepsSysEl0NoOkME m) :
    KeepsSysEl0NoOk (SailME.run m) := by
  intro s ctx; have hm := h s ctx
  simp only [SailME.run, PreSail.PreSailME.run, ExceptT.run]
  cases o : m s with
  | ok r u =>
    rw [o] at hm
    simp only [bind, EStateM.bind, o]
    cases r with
    | ok _ => exact False.elim hm
    | error e =>
      cases e with
      | inl e => simp only [throw, MonadExceptOf.throw, EStateM.throw]; cases e <;> exact hm
      | inr _ => exact False.elim hm
  | error e u =>
    rw [o] at hm
    simp only [bind, EStateM.bind, o]
    cases e <;> exact hm

private theorem ksnoME_throwUndef {α : Type} : KeepsSysEl0NoOkME (sailThrow (.Error_Undefined ()) : SailME Unit α) :=
  fun _ _ => Or.inl rfl

private theorem ksnoME_of_ksno {α : Type} {m : SailM α} (hm : KeepsSysEl0NoOk m) :
    KeepsSysEl0NoOkME (liftM m : SailME Unit α) := by
  intro s ctx; have h := hm s ctx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map]
  cases o : m s with
  | ok _ _ => rw [o] at h; exact False.elim h
  | error e _ => rw [o] at h; cases e <;> exact h

private theorem ksmernt_of_ksr {α : Type} {m : SailM α} (hm : KeepsSysEl0Read m) :
    KeepsSysEl0MEReadNT (liftM m : SailME Unit α) := by
  intro s ctx; have h := hm s ctx
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.mk,
    Functor.map, EStateM.map]
  cases o : m s with
  | ok _ _ => rw [o] at h; exact h
  | error e _ => rw [o] at h; cases e <;> exact h

private theorem ksmernt_pure {α : Type} (a : α) : KeepsSysEl0MEReadNT (pure a : SailME Unit α) :=
  fun _ _ => rfl

private theorem ksmernt_bind {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0MEReadNT m) (hk : ∀ a, KeepsSysEl0MEReadNT (k a)) : KeepsSysEl0MEReadNT (m >>= k) := by
  intro s ctx; have h1 := hm s ctx
  cases o : m s with
  | ok r u =>
    rw [o] at h1
    cases r with
    | ok a =>
      simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      have h2 := hk a u (h1.symm ▸ ctx)
      cases o2 : k a u with
      | ok r2 w =>
        rw [o2] at h2
        cases r2 with
        | ok _ => exact h2.trans h1
        | error e => cases e with | inl e => cases e <;> exact h2 | inr _ => exact False.elim h2
      | error e w => rw [o2] at h2; cases e <;> exact h2
    | error e =>
      simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      cases e with | inl e => cases e <;> exact h1 | inr _ => exact False.elim h1
  | error e u =>
    rw [o] at h1
    simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
    cases e <;> exact h1

private theorem ksmernt_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysEl0MEReadNT a) (hb : ¬ c → KeepsSysEl0MEReadNT b) : KeepsSysEl0MEReadNT (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksnoME_bind_read {α β : Type} {m : SailME Unit α} {k : α → SailME Unit β}
    (hm : KeepsSysEl0MEReadNT m) (hk : ∀ a, KeepsSysEl0NoOkME (k a)) : KeepsSysEl0NoOkME (m >>= k) := by
  intro s ctx; have h1 := hm s ctx
  cases o : m s with
  | ok r u =>
    rw [o] at h1
    cases r with
    | ok a =>
      simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      exact hk a u (h1.symm ▸ ctx)
    | error e =>
      simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
      cases e with | inl e => cases e <;> exact h1 | inr _ => exact False.elim h1
  | error e u =>
    rw [o] at h1
    simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, o]
    cases e <;> exact h1

private theorem ksnoME_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysEl0NoOkME a) (hb : ¬ c → KeepsSysEl0NoOkME b) : KeepsSysEl0NoOkME (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksnoME_bind_ite {α β : Type} {c : Prop} [Decidable c] {a b : SailME Unit α} {k : α → SailME Unit β}
    (ha : c → KeepsSysEl0NoOkME (a >>= k)) (hb : ¬ c → KeepsSysEl0NoOkME (b >>= k)) :
    KeepsSysEl0NoOkME ((if c then a else b) >>= k) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem ksnoME_bind_assoc {α β γ : Type} {m : SailME Unit α} {f : α → SailME Unit β} {g : β → SailME Unit γ}
    (h : KeepsSysEl0NoOkME (m >>= fun a => f a >>= g)) : KeepsSysEl0NoOkME ((m >>= f) >>= g) := by
  simpa only [bind_assoc] using h

private theorem ksnoME_bind_throwUndef {α β : Type} {k : α → SailME Unit β} :
    KeepsSysEl0NoOkME ((sailThrow (.Error_Undefined ()) : SailME Unit α) >>= k) := fun _ _ => Or.inl rfl

private theorem unalloc_read_noOk (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (hcrn0 : CRn ≠ 0#4) (hcrn11 : CRn ≠ 11#4) (hcrn15 : CRn ≠ 15#4) :
    KeepsSysEl0NoOk (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm true t) := by
  have hcrn0b : (CRn == 0b0000#4) = false := beq_false_of_ne hcrn0
  have hrcs_false : (((((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b01#2) ||
      ((Sail.BitVec.castWidth (m := 2) (BitVec.slice op0 0 2)) == 0b11#2)) &&
      (((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1011#4) ||
      ((Sail.BitVec.castWidth (m := 4) (BitVec.slice CRn 0 4)) == 0b1111#4))) : Bool) = false := by
    have hslice4 : ∀ x : BitVec 4, Sail.BitVec.castWidth (m := 4) (BitVec.slice x 0 4) = x := by decide
    rw [hslice4 CRn, beq_false_of_ne hcrn11, beq_false_of_ne hcrn15]; simp
  have hrcs2 : ((CRn == 11#4 || CRn == 15#4) : Bool) = false := by
    rw [beq_false_of_ne hcrn11, beq_false_of_ne hcrn15]; rfl
  unfold AArch64_UnallocatedSysRegAccess
  refine ksno_sailME_run ?_
  simp only [hcrn0b, hrcs_false, hrcs2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true, pure_bind]
  repeat' (first
    | ev_beta | ev_jp | ev_hyp
    | (ev_last_head Bind.bind; first
        | (refine ksnoME_bind_read ?_ (fun _ => ?_); focus (
            repeat' (first
              | ev_beta | ev_jp | ev_hyp
              | (ev_last_head Bind.bind; refine ksmernt_bind ?_ (fun _ => ?_))
              | (ev_last_head ite; refine ksmernt_ite (fun _ => ?_) (fun _ => ?_))
              | (ev_last_head Pure.pure; exact ksmernt_pure _)
              | (apply ksmernt_of_ksr; first
                  | ksr_mrs_leaf
                  | (ev_last_head ArmFull.Functions.AArch64_SystemAccessTrap;
                      exact ksr_trap _ _ (by decide) (by decide))
                  | (ev_last_head ArmFull.Functions.HaveFGTExt;
                      exact ksr_of_kr (by unfold HaveFGTExt; exact kr_isFeatureImplemented _))
                  | (ev_last_head ArmFull.Functions.HaveFeatTIDCP1;
                      exact ksr_of_kr (by unfold HaveFeatTIDCP1; exact kr_isFeatureImplemented _))
                  | (ev_last_head ArmFull.Functions.IsInHost;
                      exact ksr_of_kr kr_isInHost)));
            done))
        | (refine ksnoME_bind_ite (fun _ => ?_) (fun _ => ?_))
        | (exact ksnoME_bind_throwUndef)
        | (refine ksnoME_bind_assoc ?_))
    | (ev_last_head ite; refine ksnoME_ite (fun _ => ?_) (fun _ => ?_))
    | (ev_last_head ArmFull.sailThrow; exact ksnoME_throwUndef)
    | (apply ksnoME_of_ksno; first
        | (ev_last_head ArmFull.sailThrow; exact ksno_throwUndef)
        | (ev_last_head ArmFull.Functions.AArch64_SystemAccessTrap; exact ksno_trap _ _ (by decide) (by decide))))

private theorem brb_seg0_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg0 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg0 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg0
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg1_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg1 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg1 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg1
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg2_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg2 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg2 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg2
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg3_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg3 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg3 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg3
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg4_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg4 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg4 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg4
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg5_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg5 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg5 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg5
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg6_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg6 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg6 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg6
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg7_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg7 el 2#2 1#3 8#4 op2 CRm t) := by
  have h : AArch64_AutoGen_SysRegRead__seg7 el 2#2 1#3 8#4 op2 CRm t = pure true := by
    funext u; unfold AArch64_AutoGen_SysRegRead__seg7
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    refine seg_ite_false (cond_false_of_ne rfl) ?_
    rfl
  rw [h]; exact ksnoseg_pure_true

private theorem brb_seg8_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOkSeg (AArch64_AutoGen_SysRegRead__seg8 el 2#2 1#3 8#4 op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg8
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f576b69cab3c9e91_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_68f733837a85950e_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_4ae3373d3e11ea10_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ea333ab47e4a6f1e_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_12a374a1337f2158_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_004189f53be4d3aa_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_956d322b1e39b0ab_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_6c58e23173be8c63_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_97b6117930948ca0_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f0d2234cd65ac731_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d553e16381f68050_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_b4a0ffb7768f7021_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_76723f8ffeba3316_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_167b0f9ad00f744c_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ca6fd21020d85edf_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_059543eab5e966b1_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_cd25feee447def98_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_1238ef792e876294_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_a11664a8ed6f4106_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_5328c51266b81007_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d0c46fd015ceb879_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_0dff5d276a18ac1b_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_5d1dd861f0ff77ac_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_2c600906402c2b67_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_d6c042d579aad6ae_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_0b0a91ffc847ffa1_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_923e32fe7fade07e_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_48bbd285cc41ccf1_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_f4230c6e2734deb4_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_e899a449a42d0451_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_06cfcedba145d8be_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBINF_EL1_SysRegRead_ecdadc5359d94302_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e84fec146c0ec53c_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1f756e7f398b2913_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_ae456def5b2d3877_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (by unfold BRBTGT_EL1_SysRegRead_f716b6b4ae3bca3e; repeat' (first | ksno_step | split))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_4a26f7681cbb4b61_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_af7e58d50faba266_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a1836a366d3770a4_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_39b283daffc26b48_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0763623dddebed93_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_e6294ef271ec9fdd_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d0b2b38c41380e27_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_78b71d697e3a7c27_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_523b8e4201ff85d3_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (by unfold BRBTGT_EL1_SysRegRead_f85da45410915871; repeat' (first | ksno_step | split))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_3acb3c110dfc9028_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_d83abc0d01ceb716_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_901e3d710db08495_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a19b60211eaf5d17_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_836220a18820905f_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_6d006e7c7c1ea2f2_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_1af5178ad600d3a5_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_71b2c8fc1498b4b2_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (by unfold BRBTGT_EL1_SysRegRead_f2e343a383a585f8; repeat' (first | ksno_step | split))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_b9c401f4aafa6cae_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2323d292faaf2c52_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_0b4f89fe1c4542ef_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_a58bd53c7eda75fe_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_45c85163047bb4e9_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_c2018b407cd053ad_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_cea01bf612be4740_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_2def60c5cd956968_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBTGT_EL1_SysRegRead_61af63a696814dc5_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_33c4b2eee9151575_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_629d83cb2c3319a3_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_d2ff5f8a61d06f9b_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_ef5027149f4fd69e_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_66c1c459776c066e_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_561515c0c6afe1b8_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_832b319ba0979511_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_b1d7d5499745f113_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  refine ksnoseg_ite (fun _ => ksnoseg_handler (ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_2ff088f1ef08febc_el0 el 2#2 1#3 8#4 op2 CRm t))) fun _ => ?_
  exact ksnoseg_pure_true

private theorem brb_seg9_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead__seg9 el 2#2 1#3 8#4 op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead__seg9
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1ffd06111e3a6e95_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0b650e0ab6d1b44c_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_1c94f14d1fd6245f_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_3ce62e599c7c836c_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_42de11a512022e40_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6a646a8b097b9662_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_442e3527ac440384_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5b4b28442256ea43_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_cf9b7af02d181adc_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_52d32e2fdd778cdd_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_843d617412783cba_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_97cc6af3e6810121_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_6c5c1f71c6436b80_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_867cb054c07cff2f_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_e1966593749d3d3f_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_0343a6528d6efd4c_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_7c36b32dfd995b27_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_4a79da6f3039aa0b_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_a985e159abb6644f_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_54e43d4416534fcb_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_5dedf70f29c9772d_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_612f81995305025e_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun _ => ksno_of_el0_undef (SystemEl0Undefined.BRBSRC_EL1_SysRegRead_995cc54bcb3d899c_el0 el 2#2 1#3 8#4 op2 CRm t)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by decide)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksno_ite (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact unalloc_read_noOk 2#2 1#3 8#4 op2 CRm t (by decide) (by decide) (by decide)

theorem autoGen_read_brb_noOk (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    KeepsSysEl0NoOk (AArch64_AutoGen_SysRegRead el 2#2 1#3 8#4 op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead
  exact ksno_chain_seg (brb_seg0_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg1_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg2_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg3_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg4_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg5_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg6_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg7_noOk el op2 CRm t) <|
    ksno_chain_seg (brb_seg8_noOk el op2 CRm t) <|
    brb_seg9_noOk el op2 CRm t

private theorem ksog_PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_53822901bce95688 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_53822901bce95688 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_53822901bce95688
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_1182d540f254acac (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_1182d540f254acac el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_1182d540f254acac
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_0593376102dfa06d (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_0593376102dfa06d el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_0593376102dfa06d
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_10f19f05478e0298
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_3152dcccddae7402
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_953a504769c668b0 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_953a504769c668b0 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_953a504769c668b0
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_74117943f83c7293 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_74117943f83c7293 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_74117943f83c7293
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_187174725e559008 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_187174725e559008 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_187174725e559008
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_1f37321b901f8989 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_1f37321b901f8989 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_1f37321b901f8989
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_1a04be91449acb40 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_1a04be91449acb40 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_1a04be91449acb40
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_59df350d04568b64 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_59df350d04568b64 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_59df350d04568b64
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_264c590d45142978 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_264c590d45142978 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_264c590d45142978
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_49df7d27e017454d (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_49df7d27e017454d el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_49df7d27e017454d
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf
  repeat' (first | ksog_step | split)

private theorem ksog_PMEVTYPER_EL0_SysRegRead_303aca4655281092 (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5) :
    KeepsSysEl0OnlyGpr t (PMEVTYPER_EL0_SysRegRead_303aca4655281092 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold PMEVTYPER_EL0_SysRegRead_303aca4655281092
  repeat' (first | ksog_step | split)

private theorem pmev_seg0_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg0 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg0
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg1_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg1 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg1
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg2_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg2 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg2
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c15 (by by_cases h1 : CRm = 15#4 <;> by_cases h2 : op2 = 7#3 <;> simp_all)]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_e5a283ed2b79bd84 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_32b4fcb392e5c312 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_53822901bce95688 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_593e15d8d87f3370 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_6eef6c9d0ea660a1 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_fccbe0710386c98a el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_bddfd936634ddadc el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_6d59e307d3cd7a1c el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_748d6e2e7bd869de el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_e23b48b5ac325a95 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_6b9b795fff65a19d el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_3fd74d86919a41a5 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_693e4ccc8252a9a7 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_ef3a8d2a7921c11c el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_73ed225f0812fbfc el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_0d3db5f733fce750 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_c3ba32793ae88442 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_3cf749b2a6f0d8e8 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_1182d540f254acac el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_ca58b1e5989f1015 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_0593376102dfa06d el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_a360f253ceba1de0 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_10f19f05478e0298 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_2a52665b668ba6a3 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_1ab539f73d82d8d9 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_0fa6d9f54f3566c9 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_776dc50ca01e0285 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_3152dcccddae7402 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_2f26e246b6e98799 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_81c5bd2bbc23b640 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVCNTR_EL0_SysRegRead_ed4b4b8084b6d41d el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg3_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg3 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg3
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg4_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg4 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg4
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_82c0bc230c1e3204 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_6f9a48444f4b276b el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_3420cbf7b2d038f8 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_953a504769c668b0 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_cd99afc01b24bf2b el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_c8e002b2195e5a12 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_74117943f83c7293 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_13c3c0867de835a2 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_b06bc5007c474af3 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_187174725e559008 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_b63b7d8fea5e18df el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_c8e92c1375bb4b38 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_161a91be0c63b6f4 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_b777b07a1ab3a531 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_6096f129eb2ac985 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_d41d3960b7ebf0de el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_14beb5e8e42eceb3 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_073a4fe6d2f5a921 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_4d7b8571d7d827fa el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_50be283a37e4fd31 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_1f37321b901f8989 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_a6915f5d07275c6c el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_1a04be91449acb40 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_59df350d04568b64 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_12c2ea6445066d74 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_264c590d45142978 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_1dbe5107f25be020 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_49df7d27e017454d el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_c20edd6d6b9803a3 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_b0eea7edf1a1fecf el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun _ => ksogseg_handler t (ksog_PMEVTYPER_EL0_SysRegRead_303aca4655281092 el op2 CRm t)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg5_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg5 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg5
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg6_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg6 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg6
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_c1 (beq_false_of_ne (by intro heq; subst heq; revert hge8; decide))]; decide)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg7_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg7 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg7
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg8_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGprSeg t (AArch64_AutoGen_SysRegRead__seg8 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg8
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksogseg_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksogseg_pure_true t

private theorem pmev_seg9_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead__seg9 el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead__seg9
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by decide)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  refine ksog_ite t (fun h => absurd h (by rw [cond_false_of_ne rfl]; exact Bool.false_ne_true)) fun _ => ?_
  exact ksog_of_ksno t (unalloc_read_noOk 3#2 3#3 14#4 op2 CRm t.toNat (by decide) (by decide) (by decide))

theorem autoGen_read_pmev_onlyGpr (el : BitVec 2) (op2 : BitVec 3) (CRm : BitVec 4) (t : BitVec 5)
    (hge8 : CRm.toNat ≥ 8) (hne31 : ¬(CRm = 15#4 ∧ op2 = 7#3)) :
    KeepsSysEl0OnlyGpr t (AArch64_AutoGen_SysRegRead el 3#2 3#3 14#4 op2 CRm t.toNat) := by
  unfold AArch64_AutoGen_SysRegRead
  exact ksog_chain_seg t (pmev_seg0_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg1_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg2_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg3_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg4_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg5_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg6_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg7_onlyGpr el op2 CRm t hge8 hne31) <|
    ksog_chain_seg t (pmev_seg8_onlyGpr el op2 CRm t hge8 hne31) <|
    pmev_seg9_onlyGpr el op2 CRm t hge8 hne31

end IsaWitness.Std.UserView.Decode
end
