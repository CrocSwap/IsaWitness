/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.Effects
public import IsaWitness.Std.Forms.ScalarFP.ResultRefinement.Defs
import all IsaWitness.Std.Forms.ScalarFP.ResultRefinement.Defs

@[expose] public section

/-! Attach a proved result invariant while retaining each typed scalar FP effect. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP.Effects

theorem refineResult_bind {α β : Type} {p : α → Prop} (m : Effects α)
    (h : m.Returns p) (k : α → Effects β) :
    (refineResult m h >>= fun x => k x.val) = (m >>= k) := by
  induction m with
  | pure a => rfl
  | alternate next ih =>
    exact congrArg alternate (funext fun a => ih a (h a))
  | query q next ih =>
    exact congrArg (query q) (funext fun a => ih a (h a))
  | ufc next ih =>
    exact congrArg ufc (ih h)
  | tinyRound fpexc next ih =>
    exact congrArg (tinyRound fpexc) (ih h)
  | bump site next ih =>
    exact congrArg (bump site) (ih h)
  | choose site generator choice recorded next ih =>
    exact congrArg (choose site generator choice recorded) (funext fun a => ih a (h a))
  | fpException except fpcr next ih =>
    exact congrArg (fpException except fpcr) (ih h)
  | raise e => rfl

theorem sail_refineResult_bind {α β : Type} {p : α → Prop}
    (m : Effects α) (h : m.Returns p)
    (refined : {a : α // p a} → SailM β) (original : α → SailM β)
    (same : ∀ a, refined a = original a.val) :
    ((refineResult m h).sail >>= refined) = (m.sail >>= original) := by
  have forget : ((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) = m.sail := by
    have eq := congrArg sail (refineResult_bind m h (fun a => (pure a : Effects α)))
    rw [sail_bind_effect, sail_bind_effect] at eq
    change ((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) =
      (m.sail >>= fun a => (Pure.pure a : SailM α)) at eq
    simpa only [bind_pure] using eq
  calc
    ((refineResult m h).sail >>= refined) =
        ((refineResult m h).sail >>= fun a => original a.val) :=
      congrArg ((refineResult m h).sail >>= ·) (funext same)
    _ = (((refineResult m h).sail >>= fun a => (Pure.pure a.val : SailM α)) >>= original) := by
      simp only [bind_assoc, pure_bind]
    _ = (m.sail >>= original) := congrArg (· >>= original) forget

theorem returns_bind {α β : Type} {m : Effects α} {k : α → Effects β}
    {p : α → Prop} {q : β → Prop} (h : m.Returns p) (after : ∀ a, p a → (k a).Returns q) :
    (m >>= k).Returns q := by
  induction m with
  | pure a => exact after a h
  | alternate next ih => exact fun b => ih b (h b)
  | query q next ih => exact fun b => ih b (h b)
  | ufc next ih => exact ih h
  | tinyRound fpexc next ih => exact ih h
  | bump site next ih => exact ih h
  | choose site generator choice recorded next ih => exact fun x => ih x (h x)
  | fpException except fpcr next ih => exact ih h
  | raise e => trivial

theorem returns_all {α : Type} (m : Effects α) : m.Returns (fun _ => True) := by
  induction m <;> simp only [Returns] <;> assumption

end IsaWitness.Std.Forms.ScalarFP.Effects
