/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTactic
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

/-! ### `SailME Unit` lifting (`KeepsSysEl0ME`) and `AArch64_UnallocatedSysRegAccess` (write) -/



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
  fun s _ => Or.inl ⟨rfl, sameRMTL_refl s⟩

theorem ksme_res_of_same {α : Type} {s t : State} (h : SameRMT s t)
    (r : EStateM.Result (Error exception) State (Except (Error exception ⊕ Unit) α))
    (hr : El0MEOK t r) : El0MEOK s r := by
  rcases r with ⟨r, u⟩ | ⟨e, u⟩
  · rcases r with e | a
    · rcases e with err | x
      · cases err <;> first | exact ErrV2.of_same h hr | exact hr
      · exact hr
    · exact hr
  · cases e <;> first | exact ErrV2.of_same h hr | exact hr

theorem ku_assert (g : Bool) (msg : String) (hg : g = true) : KeepsEl0User (ArmFull.assert g msg) := by
  intro s h0 hn; subst hg; exact ⟨h0, hn⟩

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
      have h2 := hk a t (SysEl0Ctx.of_same h1 ctx)
      cases o2 : k a t with
      | ok r2 u =>
        rw [o2] at h2
        cases r2 with
        | ok _ => exact h1.trans h2
        | error e2 => cases e2 with
          | inr _ => exact h1.trans h2
          | inl err => cases err <;> first | exact ErrV2.of_same h1 h2 | exact h2
      | error e u => rw [o2] at h2; cases e <;> first | exact ErrV2.of_same h1 h2 | exact h2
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
      | inr _ => exact ⟨h1.regs ▸ ctx.el0, h1.regs ▸ ctx.a64⟩
      | inl err => cases err <;> exact h1
    | ok a => dsimp only; exact ksme_res_of_same h1 _ (hk a t (SysEl0Ctx.of_same h1 ctx))
  | error e t => rw [o] at h1; cases e <;> exact h1

theorem ksme_ite {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (ha : c → KeepsSysEl0ME a) (hb : ¬ c → KeepsSysEl0ME b) : KeepsSysEl0ME (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ksme_bind_throwUndef {α β : Type} {m : SailME Unit α} (hm : KeepsSysEl0MERead m) :
    KeepsSysEl0ME (m >>= fun _ => (sailThrow (.Error_Undefined ()) : SailME Unit β)) := by
  intro s ctx
  have h := hm s ctx
  simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, EStateM.bind, pure, EStateM.pure]
  cases o : m s with
  | ok r t =>
    rw [o] at h; dsimp only
    cases r with
    | error e => dsimp only; cases e with
      | inr _ => exact ⟨h.regs ▸ ctx.el0, h.regs ▸ ctx.a64⟩
      | inl err => cases err <;> exact h
    | ok _ => dsimp only; exact Or.inl ⟨rfl, h.toL⟩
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
  refine ku_bind (ku_assert _ _ h1) fun _ =>
    ku_bind (ku_assert _ _ h2) fun _ =>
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
  | error e t => rw [o] at h; exact h.elim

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
  | error e t => rw [o] at h; exact h.elim

theorem ksme_bind_assoc {α β γ : Type} {m : SailME Unit α} {f : α → SailME Unit β} {g : β → SailME Unit γ}
    (h : KeepsSysEl0ME (m >>= fun a => f a >>= g)) : KeepsSysEl0ME ((m >>= f) >>= g) := by
  simpa only [bind_assoc] using h

theorem ksme_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailME Unit α}
    (hc : ¬ c) (hb : KeepsSysEl0ME b) : KeepsSysEl0ME (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

end IsaWitness.Std.UserView.Decode.V2
end
