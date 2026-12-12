/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FpStopPrefix
public import IsaWitness.Std.Cycle.Proof.EntryCycle387
import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run

open Sail ArmFull ArmFull.Functions IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP
open IsaWitness.Std.SimdControlFacts
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: structural induction through the typed FP effect tree.
@[expose] def FpOnly {α : Type} (m : Effects α) : Prop :=
  match m with
  | .pure _ => True
  | .alternate k | .query _ k => ∀ b, FpOnly (k b)
  | .ufc k | .tinyRound _ k | .bump _ k | .fpException _ _ k => FpOnly k
  | .choose _ _ _ _ k => ∀ v, FpOnly (k v)
  | .raise _ => False

theorem FpStop.peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, FpStop (k v)) : FpStop (.peek f k) := by
  intro x s hs e t hr
  rw [Prog.run_peek] at hr
  exact h _ hs hr

theorem FpOnly.lower {α : Type} {m : Effects α} (hm : FpOnly m)
    {k : α → Prog} (hk : ∀ a, FpStop (k a)) : FpStop (m.lower k) := by
  induction m <;> simp only [FpOnly] at hm <;> rw [Effects.lower]
  case pure a => exact hk a
  case alternate next ih => exact FpStop.peek (fun v => ih v (hm v))
  case query q next ih =>
    have tail : ∀ v, FpStop ((next v).lower k) := fun v => ih v (hm v)
    cases q with
    | aarch32 => rw [ControlQuery.lower]; intro x s; exact tail false
    | streaming => rw [ControlQuery.lower]; intro x s; exact FpStop.peek tail
    | fullA64 => rw [ControlQuery.lower]; intro x s; exact askFullA64 FpStop.control tail
  case ufc next ih => exact FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
  case tinyRound b next ih =>
    split
    · exact FpStop.write setUfc_frames projRegsFP_setUfc (ih hm)
    · exact ih hm
  case bump site next ih => exact FpStop.control.bump (ih hm)
  case choose site gen pureDraw recorded next ih =>
    intro x s hs e t hr
    obtain ⟨v, hv⟩ := pureDraw (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, hv] at hr
    exact ih v (hm v) (s := bumpState site s) (execW_same (s := s) rfl rfl rfl hs) hr
  case fpException e fpcr next ih => exact FpStop.process e fpcr (ih hm)

theorem FpStop.exit {p : Prog} (hp : FpStop p) {x s : State} (hs : ExecW x s) :
    FormExitFP p x s := by
  intro t
  constructor
  · intro e hr bad
    obtain ⟨rfl, _⟩ := hp hs hr
    contradiction
  · intro hr _
    obtain ⟨_, ready, ec, eq⟩ := hp hs hr
    exact ⟨ready, Or.inr ⟨ec, eq⟩⟩

end
end IsaWitness.Std.Cycle.Proof

