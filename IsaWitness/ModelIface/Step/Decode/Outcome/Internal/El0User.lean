/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Family-agnostic EL0 no-model-error, no-SEE, and no-SError closure combinators
for full-selector System register/instruction classification (`MSR`, `MRS`, `SYS`). -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Normal results stay at EL0 AArch64; user errors are strictly `Undefined` or `ExceptionTaken`
(which simultaneously gives `NoME`, `NoSee`, and `AvoidsSErrorAt`). Non-user model errors are
    excluded. -/
def El0UserOK {α : Type} (r : EStateM.Result (Error exception) State α) : Prop :=
  match r with
  | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
  | .error _ _ => False

theorem noME_of_el0UserOK {α : Type} {m : SailM α} {s : State} (h : El0UserOK (m s)) :
    NoME m s := by
  apply noME_iff.2
  intro err t hm
  rw [hm] at h
  cases err with
  | User e => exact ⟨e, rfl⟩
  | _ => exact False.elim h

theorem noSee_of_el0UserOK {α : Type} {r : EStateM.Result (Error exception) State α}
    (h : El0UserOK r) : NoSee r := by
  cases r with
  | ok _ _ => trivial
  | error err t =>
    cases err with
    | User e =>
      rcases h with rfl | rfl <;> rfl
    | _ => exact False.elim h

theorem avoidsSError_of_el0UserOK {α : Type} {m : SailM α} {s : State} (h : El0UserOK (m s)) :
    AvoidsSErrorAt m s := by
  intro iesb t hm
  rw [hm] at h
  rcases h with h | h <;> cases h

/-- Read-only EL0 safety: does not modify `regs`, and any error is `Undefined` or `ExceptionTaken`.
    -/
def KeepsEl0Read {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False

/-- Trap-free EL0 safety: preserves EL0 AArch64 on `.ok` and only throws `Undefined` or
    `ExceptionTaken`. -/
def KeepsEl0User {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → El0UserOK (m s)

/-- Family-agnostic EL0 system-access trap contract at a fixed register snapshot `r`.
Discharged in `Chip` (e.g. `Chip.GB10.SystemTrapLiveness`) at the single entry state. -/
def SysTrapSafeAt (r : Regs) : Prop :=
  ∀ target ec (u : State), u.regs = r →
    (target = EL1 ∨ target = EL2 ∨ target = EL3) →
    (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) →
    El0UserOK (AArch64_SystemAccessTrap target ec u)

/-- Full EL0 system-op safety under `PSTATE.EL = 0#2`, `PSTATE.nRW = 0#1`, and `SysTrapSafeAt
    s.regs`. -/
def KeepsEl0Sys {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → SysTrapSafeAt s.regs → El0UserOK (m s)

/-- Same-state `El0UserOK` lift from `KeepsEl0Read` to `KeepsEl0User`. -/
theorem kr_to_ku {α : Type} {m : SailM α} (hm : KeepsEl0Read m) : KeepsEl0User m := by
  intro s h0 hn
  have h := hm s h0 hn
  cases o : m s with
  | ok a t => rw [o] at h; simp only [El0UserOK, h]; exact ⟨h0, hn⟩
  | error e t => rw [o] at h; cases e <;> exact h

theorem ku_to_ks {α : Type} {m : SailM α} (hm : KeepsEl0User m) : KeepsEl0Sys m :=
  fun s h0 hn _ => hm s h0 hn

theorem kr_to_ks {α : Type} {m : SailM α} (hm : KeepsEl0Read m) : KeepsEl0Sys m :=
  ku_to_ks (kr_to_ku hm)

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
    have h2 := hk a t (by rw [h1]; exact h0) (by rw [h1]; exact hn)
    simp only [bind, EStateM.bind, o]
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h2.trans h1
    | error e u => rw [o2] at h2; cases e <;> exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kr_readReg {α : Type} (r : RegisterRef Regs α) : KeepsEl0Read (readReg r) :=
  fun _ _ _ => rfl

theorem kr_throwUndef {α : Type} : KeepsEl0Read (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun _ _ _ => Or.inl rfl

theorem kr_throwExc {α : Type} : KeepsEl0Read (sailThrow (.Error_ExceptionTaken ()) : SailM α) :=
  fun _ _ _ => Or.inr rfl

theorem kr_chooseAt (p : Primitive) (l : ChoiceLabel) : KeepsEl0Read (PreSail.chooseAt p l) :=
  fun _ _ _ => rfl

theorem kr_occLabel (site : Nat) : KeepsEl0Read (occLabel site) :=
  fun _ _ _ => rfl

theorem kr_assert (g : Bool) (msg : String) (hg : g = true) : KeepsEl0Read (ArmFull.assert g msg) :=
  by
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

/-! ### `KeepsEl0User` combinators -/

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
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ku_writeReg {α : Type} (r : RegisterRef Regs α) (v : α)
    (hp : ∀ regs, (r.set v regs).PSTATE.EL = regs.PSTATE.EL ∧
      (r.set v regs).PSTATE.nRW = regs.PSTATE.nRW) :
    KeepsEl0User (writeReg r v) := by
  intro s h0 hn
  simp only [writeReg, PreSail.writeReg_apply, El0UserOK]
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

/-! ### `KeepsEl0Sys` combinators -/

theorem ks_pure {α : Type} (a : α) : KeepsEl0Sys (pure a : SailM α) :=
  ku_to_ks (ku_pure a)

theorem ks_throwUndef {α : Type} : KeepsEl0Sys (sailThrow (.Error_Undefined ()) : SailM α) :=
  kr_to_ks kr_throwUndef

theorem ks_throwExc {α : Type} : KeepsEl0Sys (sailThrow (.Error_ExceptionTaken ()) : SailM α) :=
  kr_to_ks kr_throwExc

theorem ks_bind_read {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Read m) (hk : ∀ a, KeepsEl0Sys (k a)) : KeepsEl0Sys (m >>= k) := by
  intro s h0 hn htr
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact hk a t (by rw [h1]; exact h0) (by rw [h1]; exact hn) (by rw [h1]; exact htr)
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ks_bind_user {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0User m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0Sys (m >>= k) :=
  ku_to_ks (ku_bind hm hk)

theorem ks_trap (target : BitVec 2) (ec : Int)
    (ht : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (hec : ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29) :
    KeepsEl0Sys (AArch64_SystemAccessTrap target ec) :=
  fun s _ _ htr => htr target ec s rfl ht hec

theorem ks_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0Sys a) (hb : ¬ c → KeepsEl0Sys b) : KeepsEl0Sys (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ks_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsEl0Sys (a h)) (hb : ∀ h, KeepsEl0Sys (b h)) :
    KeepsEl0Sys (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

/-- Eliminates the `if (__PSTATE_EL == EL0)` branch immediately when reading `PSTATE` at EL0. -/
theorem ks_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsEl0Sys (k p)) :
    KeepsEl0Sys (readReg Register.PSTATE >>= k) := by
  intro s h0 hn htr
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE h0 hn s h0 hn htr

/-- Eliminates `if (el == EL0)` on `KeepsEl0Read` when reading `PSTATE` at EL0. -/
theorem kr_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsEl0Read (k p)) :
    KeepsEl0Read (readReg Register.PSTATE >>= k) := by
  intro s h0 hn
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE h0 hn s h0 hn

/-- `KeepsEl0Sys` from a direct same-state EL0-undefined equation (`SystemEl0Undefined.*`). -/
theorem ks_of_el0_undef {α : Type} {m : SailM α}
    (h : ∀ s, s.regs.PSTATE.EL = 0#2 → m s = .error (.User (.Error_Undefined ())) s) :
    KeepsEl0Sys m := by
  intro s h0 _ _
  rw [h s h0]
  exact Or.inl rfl

end IsaWitness.Std.UserView.Decode
end
