/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Entry.StepWeaken

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof.S3V2
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

theorem runOK_mono {α : Type} {I I' E E' : State → Prop}
    (hI : ∀ s, I s → I' s) (hE : ∀ s, E s → E' s)
    {r : EStateM.Result (Sail.Error exception) State α} (h : RunOK I E r) : RunOK I' E' r := by
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact hI t h
  · cases e with
    | User eu =>
      unfold RunOK at h ⊢
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact ⟨h.1, hE t h.2⟩
      · simp only [ht, ↓reduceIte] at h ⊢; exact ⟨h.1, hI t h.2⟩
    | _ => exact h

theorem runOK2_mono {α : Type} {Is Is' Iw Iw' E E' : State → Prop}
    (hIs : ∀ s, Is s → Is' s) (hIw : ∀ s, Iw s → Iw' s) (hE : ∀ s, E s → E' s)
    {r : EStateM.Result (Sail.Error exception) State α} (h : RunOK2 Is Iw E r) :
    RunOK2 Is' Iw' E' r := by
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact hIs t h
  · cases e with
    | User eu =>
      unfold RunOK2 at h ⊢
      by_cases ht : IsExceptionTaken eu = true
      · simp only [ht, ↓reduceIte] at h ⊢; exact ⟨h.1, hE t h.2⟩
      · simp only [ht, ↓reduceIte] at h ⊢; exact ⟨h.1, hIw t h.2⟩
    | _ => exact h

variable {W : Footprint} {sX : State}

theorem ps_map {α β : Type} (f : α → β) {m : SailM α} (h : Ps W sX m) : Ps W sX (f <$> m) := by
  intro s hs
  have hm := h s hs
  change RunOK2 _ _ _ (EStateM.map f m s)
  unfold EStateM.map
  cases om : m s with
  | ok a t => rw [om] at hm; exact hm
  | error e t => rw [om] at hm; cases e <;> exact hm

theorem pt_map {α β : Type} (f : α → β) {m : SailM α} (h : Pt W sX m) : Pt W sX (f <$> m) := by
  intro s hs
  have hm := h s hs
  change RunOK2 _ _ _ (EStateM.map f m s)
  unfold EStateM.map
  cases om : m s with
  | ok a t => rw [om] at hm; exact hm
  | error e t => rw [om] at hm; cases e <;> exact hm

theorem pw_map {α β : Type} (f : α → β) {m : SailM α} (h : Pw W sX m) : Pw W sX (f <$> m) := by
  intro s hs
  have hm := h s hs
  change RunOK _ _ (EStateM.map f m s)
  unfold EStateM.map
  cases om : m s with
  | ok a t => rw [om] at hm; exact hm
  | error e t => rw [om] at hm; cases e <;> exact hm

theorem ps_throw_untaken {α : Type} (e : exception) (ha : AllowedExc e)
    (h : IsExceptionTaken e = false) :
    Ps W sX (throw (.User e) : SailM α) := by
  intro s hs
  change RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (.error (.User e) s)
  simp only [RunOK2, h, Bool.false_eq_true, ↓reduceIte]
  exact ⟨ha, execW_of_execInvW hs⟩

theorem pw_throw_untaken {α : Type} (e : exception) (ha : AllowedExc e)
    (h : IsExceptionTaken e = false) :
    Pw W sX (throw (.User e) : SailM α) := by
  intro s hs
  change RunOK (ExecW sX) (ExcTakenDone W sX) (.error (.User e) s)
  simp only [RunOK, h, Bool.false_eq_true, ↓reduceIte]
  exact ⟨ha, hs⟩

end IsaWitness.Std.Cycle.Proof
