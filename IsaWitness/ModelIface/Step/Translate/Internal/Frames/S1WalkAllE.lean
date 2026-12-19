/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkStageOneFrame
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.LoopBodies
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Step.Shims

/-!
Snapshot-carrying universal result predicates for the walk (`AllS` for `SailM`, `AllE` for
  `SailME`).
Every state reached keeps `base`'s `walkSnapshot`, so register facts outside `walkWrites`
(TLB modelling off, FEAT_RME off) hold at every intermediate point of the walk.
-/


variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false

/-- Every successful result of `m`, from any state sharing `base`'s walk snapshot, keeps that
  snapshot
and satisfies `P`. -/
def AllS {α : Type} (base : State) (P : α → Prop) (m : SailM α) : Prop :=
  ∀ s, walkSnapshot s = walkSnapshot base → ∀ v t, m s = .ok v t →
    walkSnapshot t = walkSnapshot base ∧ P v

/-- The early-return version: normal results satisfy `Pok`, early returns satisfy `Pth`. -/
def AllE {ε α : Type} (base : State) (Pok : α → Prop) (Pth : ε → Prop) (m : SailME ε α) : Prop :=
  ∀ s, walkSnapshot s = walkSnapshot base → ∀ r t, ExceptT.run m s = EStateM.Result.ok r t →
    walkSnapshot t = walkSnapshot base ∧
    match r with
    | .ok a => Pok a
    | .error (.inr e) => Pth e
    | .error (.inl _) => True

theorem AllS.pure {α : Type} {base : State} {v : α} {P : α → Prop} (h : P v) :
    AllS base P (Pure.pure v : SailM α) := by
  intro s hs w t hr
  cases hr
  exact ⟨hs, h⟩

theorem AllS.bind {α β : Type} {base : State} {x : SailM α} {f : α → SailM β} {Q : α → Prop}
    {P : β → Prop} (hx : AllS base Q x) (hf : ∀ a, Q a → AllS base P (f a)) :
    AllS base P (x >>= f) := by
  intro s hs v t hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a u h1
    obtain ⟨hu, hq⟩ := hx s hs a u h1
    exact hf a hq u hu v t hr
  · cases hr

theorem AllS.ite {α : Type} {base : State} {c : Prop} [Decidable c] {x y : SailM α} {P : α → Prop}
    (hx : c → AllS base P x) (hy : ¬c → AllS base P y) : AllS base P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem AllS.mono {α : Type} {base : State} {m : SailM α} {P Q : α → Prop} (h : AllS base P m)
    (hPQ : ∀ v, P v → Q v) : AllS base Q m := by
  intro s hs v t hr
  obtain ⟨ht, hp⟩ := h s hs v t hr
  exact ⟨ht, hPQ v hp⟩

/-- Any action that preserves the walk snapshot on success. -/
theorem AllS.ofPreserves {α : Type} {base : State} {m : SailM α}
    (h : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves walkSnapshot m) : AllS base (fun _ =>
      True) m := by
  intro s hs v t hr
  have := h s
  rw [hr] at this
  exact ⟨this.trans hs, trivial⟩

/-- Any action that frames the whole state (the `FrameOk` leaves: oracle draws, labels, reads). -/
theorem AllS.ofFrameOk {α : Type} {base : State} {m : SailM α} (h : FrameOk m) :
    AllS base (fun _ => True) m := by
  intro s hs v t hr
  obtain ⟨v', t', h1, fr⟩ := h s
  rw [hr] at h1
  cases h1
  refine ⟨?_, trivial⟩
  rw [← hs]
  exact congrArg (Footprint.restore walkWrites default) fr.1

theorem AllE.pure {ε α : Type} {base : State} {v : α} {Pok : α → Prop} {Pth : ε → Prop} (h : Pok v)
  :
    AllE base Pok Pth (Pure.pure v : SailME ε α) := by
  intro s hs r t hr
  cases hr
  exact ⟨hs, h⟩

theorem AllE.throw {ε α : Type} {base : State} {e : ε} {Pok : α → Prop} {Pth : ε → Prop} (h : Pth
  e) :
    AllE base Pok Pth (SailME.throw e : SailME ε α) := by
  intro s hs r t hr
  cases hr
  exact ⟨hs, h⟩

theorem AllE.bind {ε α β : Type} {base : State} {x : SailME ε α} {f : α → SailME ε β} {Q : α → Prop}
    {Pok : β → Prop} {Pth : ε → Prop} (hx : AllE base Q Pth x) (hf : ∀ a, Q a → AllE base Pok Pth
      (f a)) :
    AllE base Pok Pth (x >>= f) := by
  intro s hs r t hr
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, EStateM.bind] at hr
  split at hr
  · rename_i r1 u h1
    obtain ⟨hu, hq⟩ := hx s hs r1 u h1
    rcases r1 with (e | e) | a
    · cases hr; exact ⟨hu, trivial⟩
    · cases hr; exact ⟨hu, hq⟩
    · exact hf a hq u hu r t hr
  · cases hr

theorem AllE.lift {ε α : Type} {base : State} {m : SailM α} {Pok : α → Prop} {Pth : ε → Prop}
    (h : AllS base Pok m) : AllE base Pok Pth (liftM m : SailME ε α) := by
  intro s hs r t hr
  cases h1 : m s with
  | ok a u =>
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
      Functor.map,
      EStateM.map, h1] at hr
    cases hr
    exact h s hs _ _ h1
  | error e u =>
    simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift, ExceptT.run, ExceptT.mk,
      Functor.map,
      EStateM.map, h1] at hr
    cases hr

theorem AllE.ite {ε α : Type} {base : State} {c : Prop} [Decidable c] {x y : SailME ε α}
    {Pok : α → Prop} {Pth : ε → Prop} (hx : c → AllE base Pok Pth x) (hy : ¬c → AllE base Pok Pth
      y) :
    AllE base Pok Pth (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem AllE.map {ε α β : Type} {base : State} (g : α → β) {x : SailME ε α} {Pok : β → Prop}
    {Pth : ε → Prop} (h : AllE base (fun a => Pok (g a)) Pth x) : AllE base Pok Pth (g <$> x) := by
  intro s hs r t hr
  simp only [Functor.map, ExceptT.map, ExceptT.run, ExceptT.mk, Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i r1 u h1
    obtain ⟨hu, hq⟩ := h s hs r1 u h1
    rcases r1 with (e | e) | a <;> cases hr
    · exact ⟨hu, trivial⟩
    · exact ⟨hu, hq⟩
    · exact ⟨hu, hq⟩
  · cases hr

theorem AllE.mono {ε α : Type} {base : State} {m : SailME ε α} {P Q : α → Prop} {R S : ε → Prop}
    (h : AllE base P R m) (hPQ : ∀ v, P v → Q v) (hRS : ∀ e, R e → S e) : AllE base Q S m := by
  intro s hs r t hr
  obtain ⟨ht, hp⟩ := h s hs r t hr
  refine ⟨ht, ?_⟩
  rcases r with (e | e) | a
  · trivial
  · exact hRS _ hp
  · exact hPQ _ hp

/-- Running an early-return block: both kinds of result satisfy `P`. -/
theorem AllS.run {α : Type} {base : State} {m : SailME α α} {P : α → Prop} (h : AllE base P P m) :
    AllS base P (ArmFull.SailME.run m) := by
  intro s hs v t hr
  simp only [ArmFull.SailME.run, PreSail.PreSailME.run, ExceptT.run, Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i r u h1
    obtain ⟨hu, hp⟩ := h s hs r u h1
    rcases r with (e | e) | a <;> simp only [Pure.pure, EStateM.pure, throw, throwThe,
      MonadExceptOf.throw,
      EStateM.throw] at hr <;> cases hr
    · exact ⟨hu, hp⟩
    · exact ⟨hu, hp⟩
  · cases hr

/-- A fuel-bounded `repeat … until` loop: an invariant `I` kept by the body, with `J` holding of
  every
body output, holds (with `J`) of every normal result. -/
theorem AllE.until {ε α : Type} {base : State} (n : Nat) {cond : α → SailME ε Bool} {init : α}
    {f : α → SailME ε α} {I J : α → Prop} {Pth : ε → Prop} (hinit : I init)
    (hbody : ∀ x, I x → AllE base (fun y => I y ∧ J y) Pth (f x))
    (hcond : ∀ x, AllE base (fun _ => True) Pth (cond x)) :
    AllE base (fun y => I y ∧ J y) Pth (sailUntilFuelM n cond init f) := by
  induction n generalizing init with
  | zero =>
    intro s hs r t hr
    simp only [sailUntilFuelM, loopFuelExhausted, monadLift, MonadLift.monadLift,
      MonadLiftT.monadLift,
      ExceptT.lift, ExceptT.run, ExceptT.mk, Functor.map, EStateM.map] at hr
    simp only [MonadExcept.throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hr
    cases hr
  | succ n ih =>
    simp only [sailUntilFuelM]
    refine AllE.bind (hbody init hinit) fun x hx => AllE.bind (hcond x) fun b _ => ?_
    cases b
    · exact ih hx.1
    · exact AllE.pure hx


/-! ### Value-keeping bind shapes (so the step tactic never forgets a bound value) -/

theorem AllE.ite_bind {ε α β : Type} {base : State} {c : Prop} [Decidable c] {a b : SailME ε α}
    {f : α → SailME ε β} {Pok : β → Prop} {Pth : ε → Prop}
    (hx : c → AllE base Pok Pth (a >>= f)) (hy : ¬c → AllE base Pok Pth (b >>= f)) :
    AllE base Pok Pth ((if c then a else b) >>= f) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem AllE.pure_bind {ε α β : Type} {base : State} {v : α} {f : α → SailME ε β} {Pok : β → Prop}
    {Pth : ε → Prop} (h : AllE base Pok Pth (f v)) : AllE base Pok Pth ((Pure.pure v : SailME ε α)
      >>= f) := by
  intro s hs r t hr
  exact h s hs r t hr

theorem AllE.throw_bind {ε α β : Type} {base : State} {e : ε} {f : α → SailME ε β} {Pok : β → Prop}
    {Pth : ε → Prop} (h : Pth e) : AllE base Pok Pth ((SailME.throw e : SailME ε α) >>= f) := by
  intro s hs r t hr
  cases hr
  exact ⟨hs, h⟩

theorem AllE.bind_assoc {ε α β γ : Type} {base : State} {y : SailME ε α} {g : α → SailME ε β}
    {f : β → SailME ε γ} {Pok : γ → Prop} {Pth : ε → Prop}
    (h : AllE base Pok Pth (y >>= fun a => g a >>= f)) : AllE base Pok Pth ((y >>= g) >>= f) := by
  rw [LawfulMonad.bind_assoc]
  exact h

/-- A mapped pair-producing call whose map keeps the first component. -/
theorem AllE.mapFst {ε α β γ : Type} {base : State} {m : SailM (α × β)} {g : α × β → α × γ}
    (hg : ∀ a b, (g (a, b)).1 = a) {P : α → Prop} {Pth : ε → Prop} (h : AllS base (fun r => P r.1)
      m) :
    AllE base (fun r => P r.1) Pth (g <$> (liftM m : SailME ε (α × β))) := by
  refine AllE.map g (AllE.lift (AllS.mono h ?_))
  rintro ⟨a, b⟩ hp
  rw [hg]
  exact hp

end IsaWitness.Std.UserView.Decode.CacheWalk
