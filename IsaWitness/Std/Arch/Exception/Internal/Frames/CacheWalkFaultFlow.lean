/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import all IsaWitness.Std.Arch.Translate.Internal.Run

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

-- CORE: compose successful state-monad and early-return outcomes across bounded loops.
/-- Postcondition for each successful return from a fixed input state. -/
private def OkAt {α : Type} (action : SailM α) (s : State) (post : α → State → Prop) : Prop :=
  ∀ v t, action s = .ok v t → post v t

private theorem OkAt.bind {α β : Type} {a : SailM α} {k : α → SailM β} {s : State}
    {p : α → State → Prop} {q : β → State → Prop}
    (first : OkAt a s p) (next : ∀ v t, p v t → OkAt (k v) t q) :
    OkAt (a >>= k) s q := by
  intro result done actual
  cases started : a s with
  | error _ _ => simp only [Bind.bind, EStateM.bind, started] at actual; cases actual
  | ok v t =>
    apply next v t (first v t started) result done
    simpa only [Bind.bind, EStateM.bind, started] using actual

private theorem OkAt.skip {α β : Type} {a : SailM α} {k : α → SailM β} {s : State}
    {q : β → State → Prop} (next : ∀ v t, OkAt (k v) t q) :
    OkAt (a >>= k) s q :=
  OkAt.bind (p := fun _ _ => True) (fun _ _ _ => trivial) (fun v t _ => next v t)

private theorem OkAt.ofRuns {α : Type} {a : SailM α} {s : State} {p : α → State → Prop}
    (ran : Runs a s p) : OkAt a s p := by
  intro v t actual
  obtain ⟨r, u, got, post⟩ := ran
  rw [actual] at got
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj got
  exact post

private theorem OkAt.pure {α : Type} {v : α} {s : State} {p : α → State → Prop} (h : p v s) :
    OkAt (pure v : SailM α) s p :=
  ofRuns (Runs.pure h)

/-- Postconditions for normal and early Sail returns. A model error carries no result postcondition. -/
private def OkE {ε α : Type} (action : SailME ε α) (s : State)
    (normal : α → State → Prop) (returned : ε → State → Prop) : Prop :=
  OkAt (ExceptT.run action) s (fun r t =>
    match r with
    | .ok v => normal v t
    | .error (.inr v) => returned v t
    | .error (.inl _) => True)

private theorem OkE.ofRunsE {ε α : Type} {action : SailME ε α} {s : State}
    {normal : α → State → Prop} {returned : ε → State → Prop}
    (ran : RunsE action s normal returned) : OkE action s normal returned := by
  apply OkAt.ofRuns
  obtain ⟨v, t, actual, h⟩ := ran
  refine ⟨v, t, actual, ?_⟩
  rcases v with (e | e) | v <;> first | trivial | exact h

private theorem OkE.bind {ε α β : Type} {a : SailME ε α} {k : α → SailME ε β} {s : State}
    {p : α → State → Prop} {q : β → State → Prop} {e : ε → State → Prop}
    (first : OkE a s p e) (next : ∀ v t, p v t → OkE (k v) t q e) :
    OkE (a >>= k) s q e := by
  unfold OkE at first ⊢
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk]
  refine OkAt.bind first ?_
  intro value state prop
  rcases value with (err | value) | value
  · exact OkAt.pure trivial
  · exact OkAt.pure prop
  · exact next value state prop

private theorem OkE.lift {ε α : Type} {a : SailM α} {s : State}
    {p : α → State → Prop} {e : ε → State → Prop} (h : OkAt a s p) :
    OkE (liftM a : SailME ε α) s p e := by
  intro value done actual
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
    Functor.map, EStateM.map] at actual
  split at actual
  · rename_i v t sourceEq
    rcases EStateM.Result.ok.inj actual with ⟨rfl, rfl⟩
    exact h v t sourceEq
  · cases actual

private theorem OkE.skip {ε α β : Type} {a : SailM α} {k : α → SailME ε β} {s : State}
    {q : β → State → Prop} {e : ε → State → Prop}
    (next : ∀ v t, OkE (k v) t q e) :
    OkE ((liftM a : SailME ε α) >>= k) s q e :=
  OkE.bind (p := fun _ _ => True) (OkE.lift (fun _ _ _ => trivial)) (fun v t _ => next v t)

private theorem OkE.pure {ε α : Type} {v : α} {s : State} {p : α → State → Prop}
    {e : ε → State → Prop} (h : p v s) : OkE (pure v : SailME ε α) s p e :=
  OkAt.pure h

private theorem OkE.returned {ε α : Type} {v : ε} {s : State} {p : α → State → Prop}
    {e : ε → State → Prop} (h : e v s) : OkE (SailME.throw v : SailME ε α) s p e :=
  OkAt.pure h

private theorem OkE.run {α : Type} {action : SailME α α} {s : State}
    {post : α → State → Prop} (h : OkE action s post post) :
    OkAt (SailME.run action) s post := by
  unfold SailME.run PreSail.PreSailME.run
  refine OkAt.bind h ?_
  intro value current prop
  rcases value with (err | value) | value
  · intro _ _ actual
    cases actual
  · exact OkAt.pure prop
  · exact OkAt.pure prop

private theorem OkE.until {ε α : Type} (cond : α → Bool) (body : α → SailME ε α)
    (invariant : α → State → Prop) (returned : ε → State → Prop)
    (step : ∀ v t, invariant v t → OkE (body v) t invariant returned) :
    ∀ fuel v t, invariant v t →
      OkE (sailUntilFuelM fuel (fun x => Pure.pure (cond x)) v body) t invariant returned := by
  intro fuel
  induction fuel with
  | zero => intro v t valid value done actual; cases actual
  | succ fuel ih =>
    intro v t valid
    simp only [sailUntilFuelM]
    refine OkE.bind (step v t valid) fun next current bound => ?_
    refine OkE.bind (OkE.pure (p := fun b s => b = cond next ∧ s = current ∧ invariant next s)
      ⟨rfl, rfl, bound⟩) ?_
    rintro _ _ ⟨rfl, rfl, inv⟩
    split
    · exact OkE.pure inv
    · exact ih _ _ inv

private theorem OkE.untilPost {ε α : Type} (cond : α → Bool) (body : α → SailME ε α)
    (invariant final : α → State → Prop) (returned : ε → State → Prop)
    (step : ∀ v t, invariant v t → OkE (body v) t (fun v u => invariant v u ∧ final v u) returned) :
    ∀ fuel v t, invariant v t →
      OkE (sailUntilFuelM fuel (fun x => Pure.pure (cond x)) v body) t (fun v u => invariant v u ∧ final v u) returned := by
  intro fuel
  induction fuel with
  | zero => intro v t valid value done actual; cases actual
  | succ fuel ih =>
    intro v t valid
    simp only [sailUntilFuelM]
    refine OkE.bind (step v t valid) fun next current bound => ?_
    refine OkE.bind (OkE.pure (p := fun b s => b = cond next ∧ s = current ∧ (invariant next s ∧ final next s))
      ⟨rfl, rfl, bound⟩) ?_
    rintro _ _ ⟨rfl, rfl, inv⟩
    split
    · exact OkE.pure inv
    · exact ih _ _ inv.1


private theorem OkE.ite {ε α : Type} {a b : SailME ε α} {s : State}
    {p : α → State → Prop} {e : ε → State → Prop} {cond : Prop} [Decidable cond]
    (yes : OkE a s p e) (no : OkE b s p e) : OkE (ite cond a b) s p e := by
  split <;> assumption

private theorem OkE.map {ε α β : Type} {a : SailME ε α} {s : State}
    {q : β → State → Prop} {e : ε → State → Prop} (map : α → β)
    (h : OkE a s (fun v t => q (map v) t) e) : OkE (map <$> a) s q e := by
  unfold OkE at h ⊢
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk]
  refine OkAt.bind h ?_
  intro value current post
  rcases value with (err | value) | value
  · exact OkAt.pure trivial
  · exact OkAt.pure post
  · exact OkAt.pure post

end IsaWitness.Std.UserView.Decode.CacheWalk
