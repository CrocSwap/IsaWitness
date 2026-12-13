module
public import IsaWitness.ModelIface.Core.Interface.Laws
@[expose] public section
/-!
# ModelIface Summary: monadic kit (private)

Loops, `Eq.ndrec`, `WellFounded.Nat.fix` and the `ExceptT` run forms, derived once for any predicate
on `SailM` closed under `bind` and `pure`. The frame side instantiates it with `Respects σ`, the
relational side with `RespectsRel σ`. No model constant is unfolded except the loop combinators.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
namespace IsaWitness.ModelIface.Summary
set_option autoImplicit false

/-- A predicate on model computations closed under the monad structure. -/
structure Closed (P : {α : Type} → SailM α → Prop) : Prop where
  bind : ∀ {α β : Type} (m : SailM α) (k : α → SailM β), P m → (∀ a, P (k a)) → P (m >>= k)
  pure : ∀ {α : Type} (a : α), P (Pure.pure a : SailM α)

namespace Closed
variable {P : {α : Type} → SailM α → Prop} (C : Closed P)
include C
set_option linter.unusedSectionVars false

theorem ite' {α : Type} (c : Prop) {inst : Decidable c} (p q : SailM α) (hp : P p) (hq : P q) :
    P (@ite _ c inst p q) := by
  cases inst
  · exact hq
  · exact hp

theorem dite' {α : Type} (c : Prop) {inst : Decidable c} (p : c → SailM α) (q : ¬c → SailM α)
    (hp : ∀ h, P (p h)) (hq : ∀ h, P (q h)) : P (@dite _ c inst p q) := by
  cases inst with
  | isTrue h => exact hp h
  | isFalse h => exact hq h

theorem map' {α β : Type} (f : α → β) (p : SailM α) (hp : P p) : P (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => Pure.pure (f a)) := rfl
  rw [this]
  exact C.bind _ _ hp (fun _ => C.pure _)

theorem ndrec {γ β : Type} {a b : γ} (m : SailM β) (h : b = a) (hm : P m) :
    P (@Eq.ndrec_symm γ a (fun _ => SailM β) m b h) := by
  subst h; exact hm

theorem natFix {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → SailM β) → SailM β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → SailM β), (∀ y hy, P (rec y hy)) →
      P (F x rec)) (x : α) :
    P (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) := by
  suffices H : ∀ n x, h x < n → P (WellFounded.Nat.fix (motive := fun _ => SailM β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

/-! ### ExceptT (early-return blocks), stated on `ExceptT.run` -/

theorem bindE {ε α β : Type} (x : ExceptT ε SailM α) (f : α → ExceptT ε SailM β) (hx : P x.run)
    (hf : ∀ a, P (f a).run) : P (x >>= f).run := by
  show P (x.run >>= ExceptT.bindCont f)
  refine C.bind _ _ hx (fun r => ?_)
  cases r with
  | error e => exact C.pure _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : P (Pure.pure a : ExceptT ε SailM α).run := C.pure _
theorem throwE {ε α : Type} (e : ε) : P (throw e : ExceptT ε SailM α).run := C.pure _
theorem liftE {ε α : Type} (m : SailM α) (hm : P m) : P (ExceptT.lift m : ExceptT ε SailM α).run :=
  C.map' _ _ hm
theorem monadLiftE {ε α : Type} (m : SailM α) (hm : P m) :
    P (monadLift m : ExceptT ε SailM α).run := C.map' _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε SailM α) (hp : P p.run)
    (hq : P q.run) : P (@ite _ c inst p q).run := by
  cases inst
  · exact hq
  · exact hp

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε SailM α)
    (q : ¬c → ExceptT ε SailM α) (hp : ∀ h, P (p h).run) (hq : ∀ h, P (q h).run) :
    P (@dite _ c inst p q).run := by
  cases inst with
  | isTrue h => exact hp h
  | isFalse h => exact hq h

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε SailM α) (hx : P x.run) :
    P (f <$> x).run := by
  show P (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine C.bind _ _ hx (fun r => ?_)
  cases r <;> exact C.pure _

/-! ### Loops -/

theorem forInList {σ β : Type} (l : List σ) (b : β) (f : σ → β → SailM (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact C.pure _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine C.bind _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β) (f : σ → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact C.pureE _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine C.bindE _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact C.pureE _
    | yield b' => exact ih b'

theorem intLoop {β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hf : ∀ i h b, P (f i h b)) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine C.bind _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact C.pure _

theorem intLoopE {ε β : Type} (range : IntRange)
    (f : (i : Int) → i ∈ range → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ i h b, P (f i h b).run) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine C.bindE _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact C.pureE _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact C.pureE _

theorem forInInt {β : Type} (r : IntRange) (b : β) (f : Int → β → SailM (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn r b f) := by
  show P (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact C.intLoop _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β) (f : Int → β → ExceptT ε SailM (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn r b f).run := by
  show P (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact C.intLoopE _ _ (fun i _ c => hf i c) _ _ _

/-- Fuel loops: `fuelOut` is the predicate on the fuel-exhausted throw (unary: needs `mayFail`). -/
theorem until' {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a))
    (fuelOut : P (ArmFull.loopFuelExhausted () : SailM α)) :
    P (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOut
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact C.bind _ _ (hf _) (fun x => C.bind _ _ (hc x) (fun _ => C.ite' _ _ _ (C.pure _) (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α) (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run)
    (fuelOut : P (ArmFull.loopFuelExhausted () : SailM α)) :
    P (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact C.monadLiftE _ fuelOut
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact C.bindE _ _ (hf _) (fun x =>
      C.bindE _ _ (hc x) (fun _ => C.iteE _ _ _ (C.pureE _) (ih _)))

theorem while' {α : Type} (fuel : Nat) (cond : α → SailM Bool) (init : α) (f : α → SailM α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a))
    (fuelOut : P (ArmFull.loopFuelExhausted () : SailM α)) :
    P (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOut
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact C.bind _ _ (hc _) (fun _ => C.ite' _ _ _ (C.bind _ _ (hf _) (fun y => ih y)) (C.pure _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε SailM Bool) (init : α)
    (f : α → ExceptT ε SailM α) (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run)
    (fuelOut : P (ArmFull.loopFuelExhausted () : SailM α)) :
    P (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact C.monadLiftE _ fuelOut
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact C.bindE _ _ (hc _) (fun _ =>
      C.iteE _ _ _ (C.bindE _ _ (hf _) (fun y => ih y)) (C.pureE _))

end Closed
end IsaWitness.ModelIface.Summary
