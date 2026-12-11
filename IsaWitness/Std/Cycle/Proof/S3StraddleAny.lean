module
public import IsaWitness.Std.Cycle.Proof.S3StraddleOkR

/-! # Result-only postconditions (plan item 3.6)

`OkRany m P`: every successful run of `m`, from any state, returns a value satisfying `P`. Code that never writes
a walk-parameter field keeps it whatever it reads, so a chain of such code is handled without evaluating any of its
model calls: a non-walk-parameter value is unconstrained (`OkRany.triv`), and a walk-parameter value keeps `e0pd`.
`OkRval` combines it with `OkR` (fixed registers) for a program's prefix. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3StraddleOkR

@[expose] public section

namespace IsaWitness.Std.Cycle.Proof.S3StraddleAny
set_option autoImplicit false

def OkRany {α : Type} (m : SailM α) (P : α → Prop) : Prop :=
  ∀ t v u, m t = .ok v u → P v

theorem OkRany.triv {α : Type} (m : SailM α) : OkRany m (fun _ => True) := fun _ _ _ _ => trivial

theorem OkRany.pure {α : Type} {v : α} {P : α → Prop} (h : P v) : OkRany (Pure.pure v : SailM α) P := by
  intro t w u hr; cases hr; exact h

theorem OkRany.bind {α β : Type} {x : SailM α} {f : α → SailM β} {Q : α → Prop} {P : β → Prop}
    (hx : OkRany x Q) (hf : ∀ a, Q a → OkRany (f a) P) : OkRany (x >>= f) P := by
  intro t v u hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    exact hf a (hx _ _ _ h1) _ _ _ hr
  · cases hr

theorem OkRany.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {P : α → Prop}
    (hx : c → OkRany x P) (hy : ¬c → OkRany y P) : OkRany (if c then x else y) P := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

/-- A branch on the state (an inlined feature test); the branches may read the state too. -/
theorem OkRany.stIte {α : Type} {c : State → Bool} {x y : State → SailM α} {P : α → Prop}
    (hx : ∀ s, OkRany (x s) P) (hy : ∀ s, OkRany (y s) P) :
    OkRany (fun s => (if c s = true then x s else y s) s) P := by
  intro t v u hr
  by_cases h : c t = true
  · simp only [h, ite_true] at hr; exact hx t _ _ _ hr
  · simp only [h] at hr; exact hy t _ _ _ hr

/-- The same, for a decidable proposition. -/
theorem OkRany.stIteP {α : Type} {c : State → Prop} {inst : ∀ s, Decidable (c s)} {x y : State → SailM α}
    {P : α → Prop} (hx : ∀ s, OkRany (x s) P) (hy : ∀ s, OkRany (y s) P) :
    OkRany (fun s => (@_root_.ite (SailM α) (c s) (inst s) (x s) (y s)) s) P := by
  intro t v u hr
  by_cases h : c t
  · simp only [ite_eq_left h] at hr; exact hx t _ _ _ hr
  · simp only [ite_eq_right h] at hr; exact hy t _ _ _ hr

/-- A walk-parameter value: it keeps `e0pd = W`. -/
theorem OkRany.bindW {x : SailM S1TTWParams} {f : S1TTWParams → SailM S1TTWParams} {W : BitVec 1}
    (hx : OkRany x (fun a => a.e0pd = W)) (hf : ∀ a, a.e0pd = W → OkRany (f a) (fun a => a.e0pd = W)) :
    OkRany (x >>= f) (fun a => a.e0pd = W) :=
  OkRany.bind hx hf

theorem OkRany.mono {α : Type} {m : SailM α} {P Q : α → Prop} (h : OkRany m P) (hPQ : ∀ a, P a → Q a) :
    OkRany m Q := fun t v u hr => hPQ _ (h t v u hr)

/-- Any other value: unconstrained. -/
theorem OkRany.bindT {α β : Type} {x : SailM α} {f : α → SailM β} {P : β → Prop}
    (hf : ∀ a, OkRany (f a) P) : OkRany (x >>= f) P :=
  OkRany.bind (OkRany.triv x) (fun a _ => hf a)

theorem OkRany.bindAssoc {α β γ : Type} {x : SailM α} {f : α → SailM β} {g : β → SailM γ} {P : γ → Prop}
    (h : OkRany (x >>= fun a => f a >>= g) P) : OkRany ((x >>= f) >>= g) P := by
  rw [bind_assoc]; exact h

theorem OkRany.pureBind {α β : Type} {a : α} {f : α → SailM β} {P : β → Prop}
    (h : OkRany (f a) P) : OkRany ((Pure.pure a : SailM α) >>= f) P := by
  rw [pure_bind]; exact h

/-- `OkRval m s0 P`: every successful run of `m` from `s0`'s registers returns a value satisfying `P`. -/
def OkRval {α : Type} (m : SailM α) (s0 : State) (P : α → Prop) : Prop :=
  ∀ t v u, t.regs = s0.regs → m t = .ok v u → P v

theorem OkRval.ofOkR {α : Type} {m : SailM α} {s0 : State} {P : α → Prop} (h : OkR m s0 P) : OkRval m s0 P :=
  fun t v u ht hr => (h t v u ht hr).2

theorem OkRval.ofAny {α : Type} {m : SailM α} {s0 : State} {P : α → Prop} (h : OkRany m P) : OkRval m s0 P :=
  fun t v u _ hr => h t v u hr

theorem OkRval.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : α → Prop} {P : β → Prop}
    (hx : OkR x s0 Q) (hf : ∀ a, Q a → OkRval (f a) s0 P) : OkRval (x >>= f) s0 P := by
  intro t v u ht hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    obtain ⟨hs1, hq⟩ := hx _ _ _ ht h1
    exact hf a hq _ _ _ hs1 hr
  · cases hr

theorem OkRval.runVal {α : Type} {m : SailM α} {s0 s : State} {P : α → Prop} (h : OkRval m s0 P) {v : α}
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · rename_i w u hr; cases hv; exact h _ _ _ hs hr
  · cases hv

/-- One step of a result-only `e0pd` proof. -/
macro "any_step" : tactic => `(tactic| first
  | (refine OkRany.pure ?_; try dsimp only; first | rfl | assumption | (simp only [*]; done))
  | refine OkRany.pureBind ?_
  | refine OkRany.bindAssoc ?_
  | refine OkRany.ite (fun _ => ?_) (fun _ => ?_)
  | refine OkRany.stIte (fun _ => ?_) (fun _ => ?_)
  | refine OkRany.stIteP (fun _ => ?_) (fun _ => ?_)
  | refine OkRany.bindW ?_ (fun _ _ => ?_)
  | refine OkRany.bindT (fun _ => ?_)
  | dsimp only)

end IsaWitness.Std.Cycle.Proof.S3StraddleAny
