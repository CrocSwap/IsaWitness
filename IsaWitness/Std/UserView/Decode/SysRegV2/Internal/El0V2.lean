/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs

/-! (V2) Combinators for the pinned EL0 predicates of `El0V2Defs`, mirroring `Outcome.Internal.El0User`. -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false

theorem sameRMT_refl (s : State) : SameRMT s s := rfl

@[simp] theorem sameRMT_self (s : State) : SameRMT s s := rfl

theorem sameRMT_of {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
    SameRMT s t := by
  unfold SameRMT; rw [hr, hm, ht]

theorem SameRMT.trans {s t u : State} (h1 : SameRMT s t) (h2 : SameRMT t u) : SameRMT s u := by
  unfold SameRMT at *; exact h2.trans h1

theorem SameRMT.regs {s t : State} (h : SameRMT s t) : t.regs = s.regs := by
  unfold SameRMT at h; exact congrArg (·.1) h
theorem SameRMT.mem {s t : State} (h : SameRMT s t) : t.mem = s.mem := by
  unfold SameRMT at h; exact congrArg (·.2.1) h
theorem SameRMT.tags {s t : State} (h : SameRMT s t) : t.tags = s.tags := by
  unfold SameRMT at h; exact congrArg (·.2.2) h

theorem TrapFrom.of_same {s t u : State} (h : SameRMT s t) (ht : TrapFrom t u) : TrapFrom s u := by
  obtain ⟨target, ec, v, hv, hr, he⟩ := ht
  exact ⟨target, ec, v, h.trans hv, hr, he⟩

theorem ErrV2.of_same {s t u : State} {e : exception} (h : SameRMT s t) (he : ErrV2 t e u) : ErrV2 s e u := by
  rcases he with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · exact .inl ⟨rfl, hu.trans h.regs⟩
  · exact .inr ⟨rfl, hu.of_same h⟩

theorem ErrV2.cases {s t : State} {e : exception} (h : ErrV2 s e t) :
    e = .Error_Undefined () ∨ e = .Error_ExceptionTaken () := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

theorem El0UserOK.of_same {α : Type} {s t : State} {r : EStateM.Result (Error exception) State α}
    (h : SameRMT s t) (hr : El0UserOK t r) : El0UserOK s r := by
  cases r with
  | ok a u => exact hr
  | error e u => cases e <;> first | exact ErrV2.of_same h hr | exact hr

theorem SysEl0Ctx.of_same {s t : State} (h : SameRMT s t) (ctx : SysEl0Ctx s.regs) : SysEl0Ctx t.regs :=
  h.regs ▸ ctx

theorem errV2_undef (s : State) : ErrV2 s (.Error_Undefined ()) s := .inl ⟨rfl, rfl⟩

/-! ### `KeepsEl0Read` combinators -/

theorem kr_pure {α : Type} (a : α) : KeepsEl0Read (pure a : SailM α) :=
  fun _ _ _ => rfl

theorem kr_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Read m) (hk : ∀ a, KeepsEl0Read (k a)) : KeepsEl0Read (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    have h2 := hk a t (by rw [h1.regs]; exact h0) (by rw [h1.regs]; exact hn)
    simp only [bind, EStateM.bind, o]
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h1.trans h2
    | error e u =>
      rw [o2] at h2
      cases e with
      | User e => exact h2.of_same h1
      | _ => exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kr_readReg {α : Type} (r : RegisterRef Regs α) : KeepsEl0Read (readReg r) :=
  fun _ _ _ => rfl

theorem kr_throwUndef {α : Type} : KeepsEl0Read (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun s _ _ => errV2_undef s

theorem kr_chooseAt (p : Primitive) (l : ChoiceLabel) : KeepsEl0Read (PreSail.chooseAt p l) :=
  fun _ _ _ => rfl

theorem kr_occLabel (site : Nat) : KeepsEl0Read (occLabel site) :=
  fun _ _ _ => rfl

theorem kr_assert (g : Bool) (msg : String) (hg : g = true) : KeepsEl0Read (ArmFull.assert g msg) := by
  subst hg; exact fun _ _ _ => rfl

theorem kr_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0Read a) (hb : ¬ c → KeepsEl0Read b) : KeepsEl0Read (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kr_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsEl0Read (a h)) (hb : ∀ h, KeepsEl0Read (b h)) :
    KeepsEl0Read (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

theorem kr_map {α β : Type} (f : α → β) {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsEl0Read (f <$> m) := kr_bind hm (fun a => kr_pure (f a))

/-- Eliminates `if (el == EL0)` on `KeepsEl0Read` when reading `PSTATE` at EL0. -/
theorem kr_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsEl0Read (k p)) :
    KeepsEl0Read (readReg Register.PSTATE >>= k) := by
  intro s h0 hn
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE h0 hn s h0 hn

/-! ### `KeepsEl0User` combinators (register writes; no error after them) -/

theorem ku_pure {α : Type} (a : α) : KeepsEl0User (pure a : SailM α) :=
  fun _ h0 hn => ⟨h0, hn⟩

theorem ku_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0User m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0User (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact hk a t h1.1 h1.2
  | error e t =>
    rw [o] at h1
    exact h1.elim

/-- A read step before a register-writing tail. The read raises nothing on this path, since the tail may
write. -/
theorem ku_bind_read {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → ∃ a t, m s = .ok a t ∧ SameRMT s t)
    (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0User (m >>= k) := by
  intro s h0 hn
  obtain ⟨a, t, o, ht⟩ := hm s h0 hn
  simp only [bind, EStateM.bind, o]
  exact hk a t (by rw [ht.regs]; exact h0) (by rw [ht.regs]; exact hn)

theorem ku_writeReg {α : Type} (r : RegisterRef Regs α) (v : α)
    (hp : ∀ regs, (r.set v regs).PSTATE.EL = regs.PSTATE.EL ∧
      (r.set v regs).PSTATE.nRW = regs.PSTATE.nRW) :
    KeepsEl0User (writeReg r v) := by
  intro s h0 hn
  simp only [writeReg, PreSail.writeReg_apply]
  exact ⟨(hp s.regs).1.trans h0, (hp s.regs).2.trans hn⟩

theorem ku_writeReg_nonPstate {α : Type} (r : RegisterRef Regs α) (v : α)
    (hp : ∀ regs, (r.set v regs).PSTATE = regs.PSTATE) :
    KeepsEl0User (writeReg r v) :=
  ku_writeReg r v (fun regs => ⟨congrArg (·.EL) (hp regs), congrArg (·.nRW) (hp regs)⟩)

theorem ku_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0User a) (hb : ¬ c → KeepsEl0User b) : KeepsEl0User (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ku_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsEl0User (a h)) (hb : ∀ h, KeepsEl0User (b h)) :
    KeepsEl0User (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

end IsaWitness.Std.UserView.Decode.V2
