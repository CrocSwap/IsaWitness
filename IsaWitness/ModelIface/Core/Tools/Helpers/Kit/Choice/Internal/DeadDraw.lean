/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Choice.Defs.DeadDraw
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section

/-!
# Dead draws

The model resolves UNKNOWN values, IMPLEMENTATION DEFINED choices and CONSTRAINED UNPREDICTABLE
picks by drawing from
an oracle: the state's `choiceState`, addressed by per-site occurrence counters `choiceOcc`. A draw
is *dead* for an
output when no oracle can change that output.

* `obs s` is everything in a state except the oracle.
* `OracleVariant s s'`: the two states differ at most in the oracle.
* `DeadDraw m out`: from any two oracle variants, `m` either fails on both or succeeds on both with
equal `out`.
  `out` sees the result value and the final state; `DeadDraw.val` is the value-only form and
  `DeadDraw.obs` the
  form that also fixes the final non-oracle state.

Composition: `DeadDraw.bind` threads a result and non-oracle state that are oracle-independent;
`DeadDraw.bind_oracleOnly` drops a step that touches only the oracle (a draw whose value is unused).
A query whose
result is fixed by the registers is dead for its value (`DeadDraw.regsOnly`). Proofs about whole
model functions use
the lockstep two-run judgement of the Kit, which implies `DeadDraw` for the fields it relates.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false

theorem OracleVariant.refl (s : State) : OracleVariant s s := rfl

theorem OracleVariant.symm {s s' : State} (h : OracleVariant s s') : OracleVariant s' s := Eq.symm h

theorem OracleVariant.trans {s t u : State} (h1 : OracleVariant s t) (h2 : OracleVariant t u) :
    OracleVariant s u := Eq.trans h1 h2

theorem OracleVariant.regs {s s' : State} (h : OracleVariant s s') : s.regs = s'.regs :=
  congrArg Prod.fst h

theorem DeadDraw.mono {α β γ : Type} {m : SailM α} {out : α → State → β} (g : β → γ)
    (h : DeadDraw m out) :
    DeadDraw m fun v u => g (out v u) := fun s s' hs => by
  rcases h s s' hs with ⟨v, u, v', u', h1, h2, e⟩ | hr
  · exact .inl ⟨v, u, v', u', h1, h2, congrArg g e⟩
  · exact .inr hr

theorem DeadDraw.val_of_obs {α β : Type} {m : SailM α} (h : DeadDraw.Obs m) (out : α → β) :
    DeadDraw.Val m out :=
  DeadDraw.mono (fun p => out p.1) h

theorem DeadDraw.pure {α : Type} (v : α) : DeadDraw.Obs (Pure.pure v : SailM α) := fun s s' hs =>
  .inl ⟨v, s, v, s', rfl, rfl, by show (v, obs s) = (v, obs s'); rw [hs]⟩

theorem DeadDraw.throw {α β : Type} (e : Error exception) (out : α → State → β) :
    DeadDraw (MonadExcept.throw e : SailM α) out := fun s s' _ => .inr ⟨e, s, e, s', rfl, rfl⟩

/-- Sequencing: if `x`'s value and non-oracle final state are oracle-independent and every
continuation is dead
for `out`, so is the composite. -/
theorem DeadDraw.bind {α β γ : Type} {x : SailM α} {f : α → SailM β} {out : β → State → γ}
    (hx : DeadDraw.Obs x) (hf : ∀ a, DeadDraw (f a) out) : DeadDraw (x >>= f)
        out := fun s s' hs => by
  rcases hx s s' hs with ⟨a, u, a', u', h1, h1', e⟩ | ⟨e, u, e', u', h1, h1'⟩
  · obtain ⟨rfl, hu⟩ := Prod.mk.inj e
    rcases hf a u u' hu with ⟨b, w, b', w', h2, h2', r⟩ | ⟨e, w, e', w', h2, h2'⟩
    · exact .inl ⟨b, w, b', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
        by simp only [Bind.bind, EStateM.bind, h1', h2'], r⟩
    · exact .inr ⟨e, w, e', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
        by simp only [Bind.bind, EStateM.bind, h1', h2']⟩
  · exact .inr ⟨e, u, e', u', by simp only [Bind.bind, EStateM.bind, h1],
      by simp only [Bind.bind, EStateM.bind, h1']⟩

/-- A step that touches only the oracle, with its value unused, is dead. -/
theorem DeadDraw.bind_oracleOnly {α β γ : Type} {x : SailM α} {k : SailM β} {out : β → State → γ}
    (hx : OracleOnly x) (hk : DeadDraw k out) : DeadDraw (x >>= fun _ => k) out := fun s s' hs => by
  obtain ⟨a, u, h1, hu⟩ := hx s
  obtain ⟨a', u', h1', hu'⟩ := hx s'
  have huu : OracleVariant u u' := hu.symm.trans (hs.trans hu')
  rcases hk u u' huu with ⟨b, w, b', w', h2, h2', r⟩ | ⟨e, w, e', w', h2, h2'⟩
  · exact .inl ⟨b, w, b', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
      by simp only [Bind.bind, EStateM.bind, h1', h2'], r⟩
  · exact .inr ⟨e, w, e', w', by simp only [Bind.bind, EStateM.bind, h1, h2],
      by simp only [Bind.bind, EStateM.bind, h1', h2']⟩

theorem DeadDraw.ite {α β : Type} {c : Prop} [Decidable c] {x y : SailM α} {out : α → State → β}
    (hx : c → DeadDraw x out) (hy : ¬c → DeadDraw y out) : DeadDraw (if c then x else y) out := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

/-- A query whose result is a function of the registers and which leaves the state unchanged is
dead. -/
theorem DeadDraw.regsOnly {α : Type} {m : SailM α} (g : Regs → α)
    (h : ∀ s : State, m s = .ok (g s.regs) s) :
    DeadDraw.Obs m := fun s s' hs => .inl ⟨_, s, _, s', h s, h s',
                                       by show (_, obs s) = (_, obs s'); rw [hs.regs, hs]⟩

theorem DeadDraw.readReg {α : Type} (r : RegisterRef Regs α) : DeadDraw.Obs
    (PreSail.readReg r : SailM α) :=
  DeadDraw.regsOnly r.get fun s => by
    simp only [PreSail.readReg, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
        Pure.pure,
      EStateM.pure]

theorem OracleOnly.occLabel (n : Nat) : OracleOnly
    (PreSail.occLabel n : SailM ChoiceLabel) := fun _ =>
  ⟨_, _, rfl, rfl⟩

/-- Every pair of successful runs from oracle variants agrees on `out`; the defining use. -/
theorem DeadDraw.eq {α β : Type} {m : SailM α} {out : α → State → β} (h : DeadDraw m out)
    {s s' : State}
    (hs : OracleVariant s s') {v u v' u'} (h1 : m s = .ok v u) (h2 : m s' = .ok v' u') : out v u =
        out v' u' := by
  rcases h s s' hs with ⟨w, t, w', t', g1, g2, r⟩ | ⟨e, t, e', t', g1, _⟩
  · rw [h1] at g1; rw [h2] at g2
    cases g1; cases g2; exact r
  · rw [h1] at g1; cases g1

end IsaWitness.Std

