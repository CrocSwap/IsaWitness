/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.RL.Defs
import all IsaWitness.Std.Model.Closure.RL.Defs
public import IsaWitness.Std.Model.Closure.Core

@[expose] public section

/-!
# Closure rules for register locality

`ClosedRL` requires each register read to be determined by the selected agreement.
The locality instance supplies the memory-read lemmas. The closure tactics reuse
`ev_*` and `#prop_gen`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.RL
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)

section Generic
variable {sameRegs : Regs → Regs → Prop} {P : ∀ {α : Type}, M α → Prop} (C : ClosedRL sameRegs P)
include C

theorem sailTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p) (hh : ∀ u, P (h u)) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : M α) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  exact C.tryCatch _ _ hp (fun e => by cases e <;> first | exact hh _ | exact C.throw _)

/-- Well-founded recursion on a `Nat` measure (`f._unary` of a Sail function with `termination_by`): the
property holds for the fixpoint if each unfolding step keeps it given it for every recursive call. -/
theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → M β) → M β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → M β), (∀ y hy, P (rec y hy)) → P (F x rec)) (x : α) :
    P (WellFounded.Nat.fix (motive := fun _ => M β) h F x) := by
  suffices H : ∀ n x, h x < n → P (WellFounded.Nat.fix (motive := fun _ => M β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

/-- `ArmFull.sailTryCatch` (the ArmFull specialisation the generated code calls). -/
theorem armTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p) (hh : ∀ u, P (h u)) :
    P (ArmFull.sailTryCatch p h : M α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchG C p h hp hh

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : M α) (hp : P p) (hq : P q) :
    P (@ite _ c inst p q) := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → M α) (q : ¬ c → M α)
    (hp : ∀ h, P (p h)) (hq : ∀ h, P (q h)) : P (@dite _ c inst p q) := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc

theorem mapG {α β : Type} (f : α → β) (p : M α) (hp : P p) : P (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [this]
  exact C.bind _ _ hp (fun _ => C.pure _)

theorem ndrecG {γ β : Type} {a b : γ} (m : M β) (h : b = a) (hm : P m) :
    P (@Eq.ndrec_symm γ a (fun _ => M β) m b h) := by
  subst h; exact hm

/-! ### ExceptT (Sail's early-return blocks), stated on `ExceptT.run` -/

theorem bindE {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β) (hx : P x.run)
    (hf : ∀ a, P (f a).run) : P (x >>= f).run := by
  show P (x.run >>= ExceptT.bindCont f)
  refine C.bind _ _ hx (fun r => ?_)
  cases r with
  | error e => exact C.pure _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : P (pure a : ExceptT ε M α).run := C.pure _

theorem throwE {ε α : Type} (e : ε) : P (throw e : ExceptT ε M α).run := C.pure _

theorem liftE {ε α : Type} (m : M α) (hm : P m) : P (ExceptT.lift m : ExceptT ε M α).run :=
  mapG C _ _ hm

theorem monadLiftE {ε α : Type} (m : M α) (hm : P m) : P (monadLift m : ExceptT ε M α).run :=
  mapG C _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε M α) (hp : P p.run) (hq : P q.run) :
    P (@ite _ c inst p q).run := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε M α) (q : ¬ c → ExceptT ε M α)
    (hp : ∀ h, P (p h).run) (hq : ∀ h, P (q h).run) : P (@dite _ c inst p q).run := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε M α) (hx : P x.run) : P (f <$> x).run := by
  show P (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine C.bind _ _ hx (fun r => ?_)
  cases r <;> exact C.pure _

theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α) (hm : P m.run) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine C.bind _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact C.throw _
  · exact C.pure _
  · exact C.pure _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : P (ExceptT.run m)) : P (ArmFull.SailME.run m) := by
  unfold ArmFull.SailME.run
  exact runME C m hm

theorem throwSME {ε α : Type} (e : ε) : P (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact C.pure _

/-! ### Library functions built from the primitives -/

theorem assertG (b : Bool) (msg : String) : P (Sail.ConcurrencyInterfaceV1.PreSail.assert b msg : M Unit) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.assert
  cases b
  · exact C.throw _
  · exact C.pure _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at l xs : M α) := by
  cases xs with
  | nil => exact C.throw _
  | cons a rest =>
    show P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt (.fin rest.length) l >>= fun idx => pure ((a :: rest).get idx))
    exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at l lo hi : M Int) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at
  refine iteG C _ _ _ ?_ (C.throw _)
  exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem forMG {β : Type} (l : List β) (f : β → M PUnit) (hf : ∀ b, P (f b)) : P (List.forM l f) := by
  induction l with
  | nil => exact C.pure _
  | cons b bs ih => exact C.bind _ _ (hf b) (fun _ => ih)

theorem writeBytesG (n a : Nat) (v : BitVec (8 * n)) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.writeBytes a v : M Bool) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.writeBytes
  exact C.bind _ _ (forMG C _ _ (fun _ => C.writeByte _ _)) (fun _ => C.pure _)

theorem memWriteG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write
  refine C.bind _ _ (C.logEvent _) (fun _ => ?_)
  dsimp only
  split
  · exact C.bind _ _ (writeBytesG C _ _ _) (fun _ => C.pure _)
  · exact C.bind _ _ (C.pure _) (fun _ => C.pure _)

/-! ### Loops -/

theorem forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → M (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact C.pure _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine C.bind _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β) (f : σ → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureE C _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindE C _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureE C _
    | yield b' => exact ih b'

theorem intLoopG {β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → M (ForInStep β))
    (hf : ∀ i h b, P (f i h b)) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dif_pos hmem]
    refine C.bind _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dif_neg hmem]; exact C.pure _

theorem intLoopE {ε β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → ExceptT ε M (ForInStep β))
    (hf : ∀ i h b, P (f i h b).run) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dif_pos hmem]
    refine bindE C _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureE C _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dif_neg hmem]; exact pureE C _

theorem forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → M (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn r b f) := by
  show P (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact intLoopG C _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β) (f : Int → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn r b f).run := by
  show P (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact intLoopE C _ _ (fun i _ c => hf i c) _ _ _

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) : P (ArmFull.undefined_real_at (R := R) l () : M R) := by
  unfold ArmFull.undefined_real_at Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at
    Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at
  exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _))

theorem sqrtG {R : Type} [SailReal R] (x : R) : P (ArmFull.sqrt_real x : M R) := by
  unfold ArmFull.sqrt_real
  split
  · exact C.pure _
  · exact C.throw _

theorem fuelOutG {α : Type} : P (ArmFull.loopFuelExhausted () : M α) := by
  unfold ArmFull.loopFuelExhausted; exact C.throw _

theorem untilG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a)) : P (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOutG C
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact C.bind _ _ (hf _) (fun x => C.bind _ _ (hc x) (fun _ => iteG C _ _ _ (C.pure _) (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE C _ _ (hf _) (fun x => bindE C _ _ (hc x) (fun _ => iteE C _ _ _ (pureE C _) (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a)) : P (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG C
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact C.bind _ _ (hc _) (fun _ => iteG C _ _ _ (C.bind _ _ (hf _) (fun y => ih y)) (C.pure _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE C _ _ (hc _) (fun _ => iteE C _ _ _ (bindE C _ _ (hf _) (fun y => ih y)) (pureE C _))

end Generic

macro_rules
  | `(tactic| rl_heads $C resolving $reg) => `(tactic| first
      | ev_beta
      | rl_pure $C
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine ($C).bind _ _ ?_ (fun _ => ?_))
      | (ev_head ite; refine iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch; refine sailTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch; refine armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix; refine natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite; refine diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; refine ($C).readReg _ ?_; $reg)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($C).choose _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite; refine diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact pureE $C _)
      | (ev_head run MonadExcept.throw; exact throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact throwE $C _)
      | (ev_head run ExceptT.lift; refine liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine monadLiftE $C _ ?_)
      | (ev_head run liftM; refine monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM; refine untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM; refine whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM; refine untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM; refine whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine forInIntE $C _ _ _ (fun _ _ => ?_) | refine forInListE $C _ _ _ (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine forInIntG $C _ _ _ (fun _ _ => ?_) | refine forInListG $C _ _ _ (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact throwSME $C _)
      | ev_asrun)

macro_rules
  | `(tactic| rl_prims $C resolving $reg) => `(tactic| first
      | (refine ($C).readReg _ ?_; $reg)
      | exact ($C).logEvent _
      | exact ($C).occLabel _
      | exact ($C).chooseAt _ _
      | exact ($C).choose _
      | exact ($C).throw _
      | exact ($C).pure _
      | exact assertG $C _ _
      | exact pickG $C _ _
      | exact rangeG $C _ _ _
      | exact realG $C _
      | exact sqrtG $C _
      | exact memWriteG $C _
      | exact writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)


end IsaWitness.Std.Kit.Closure.RL
