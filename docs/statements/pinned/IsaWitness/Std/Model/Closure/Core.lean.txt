/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.Core.Defs
import all IsaWitness.Std.Model.Closure.Core.Defs
public import ArmFull
public meta import Lean

public section

/-!
# Program properties closed under the ArmFull constructs

A property `P` of Sail programs is `Closed` when it holds for `pure`, `throw`, the Sail library
primitives (register read, event log, choice oracle, byte read/write) and is preserved by `bind`.
Every such property then holds for each construct the ArmFull translation emits: `ite`/`dite`/`map`,
ExceptT early-return blocks, `IntRange` and list loops, fuel-bounded while/until loops, `assert`,
`internal_pick_at`, `undefined_range_at`, multi-byte writes and `sail_mem_write`. The memory read
primitive is the logged `sail_mem_read` (its event names the bytes read), so read-footprint properties are
`Closed` too; a property that also holds for unlogged byte reads adds `readByte` rules itself.
Register writes are left to each property (they are where properties differ).

Tactics (all keyed on program constructs or Sail library primitives, never on a specification function):
* `prop_heads C` / `prop_prims C`: one head-directed step for the property with closure proof `C`;
* `ev_cases`, `ev_casesOn`: split a `match`/`casesOn`/`rec` program on its discriminant;
* `ev_known pfx`: close a call `f args` with the generated lemma `pfx.f`;
* `ev_unfold_head`: unfold a called `ArmFull.Functions` definition;
* `#prop_gen root holds pfx by tac`: prove `pfx.f : holds @f` for every monadic `ArmFull.Functions`
  definition reachable from `root`, callees first, each at `maxHeartbeats 200000` with synchronous
  elaboration. A function `tac` cannot close is an error.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure
set_option autoImplicit false

section Generic
variable {P : ∀ {α : Type}, M α → Prop} (C : Closed P)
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

/-- A join point proved once: `B v` from `H v` and `∀ jp, H jp → B jp` (the `ev_jp` proof shape). -/
theorem jpG {β : Sort _} {H B : β → Prop} (v : β) (hv : H v) (h : ∀ jp, H jp → B jp) : B v := h v hv

open Lean Elab Tactic Meta in
/-- A `let`/`have` program. A program-valued binding (a `do` join point) is proved once: the goal splits into
`∀ xs, P (v xs)` and the body over an abstract `jp` with that fact as a hypothesis, so sequential `match`es
do not re-prove the shared continuation in every branch. A value binding is substituted. -/
elab "ev_jp" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← goalProgram t
  let .letE _ ty v b _ := p | throwError "not a let"
  let goalOf (e : Expr) : Expr :=
    let p0' := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0')
  -- program-valued: the binding's type ends in the program's own type
  let isProg ← forallTelescope ty fun _ r => do
    let pt ← inferType p
    isDefEq r pt
  unless isProg do
    replaceMainGoal [← g.replaceTargetDefEq (goalOf (b.instantiate1 v))]
    return
  let hv ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN v xs))
  let g1 ← mkFreshExprSyntheticOpaqueMVar hv
  let g2ty ← withLocalDeclD `jp ty fun c => do
    let hc ← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs))
    withLocalDeclD `hjp hc fun h => do
      mkForallFVars #[c, h] (goalOf (b.instantiate1 c))
  let g2 ← mkFreshExprSyntheticOpaqueMVar g2ty
  -- `jpG v g1 g2`, not `g2 v g1`: instantiating an assigned head mvar beta-reduces it, which substitutes the
  -- join point's body for every use of `jp`/`hjp` (exponential in the number of nested join points)
  let H ← withLocalDeclD `jp ty fun c => do
    mkLambdaFVars #[c] (← forallTelescope ty fun xs _ => do mkForallFVars xs (goalOf (mkAppN c xs)))
  let B ← withLocalDeclD `jp ty fun c => do mkLambdaFVars #[c] (goalOf (b.instantiate1 c))
  let u ← getLevel ty
  g.assign (mkAppN (mkConst ``jpG [u]) #[ty, H, B, v, g1, g2])
  let (_, g2') ← g2.mvarId!.introNP 2
  let arity ← forallTelescope ty fun xs _ => pure xs.size
  let (_, g1') ← g1.mvarId!.introNP arity
  replaceMainGoal [g1', g2']

/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "prop_heads " term:max : tactic
macro_rules
  | `(tactic| prop_heads $C) => `(tactic| first
      | ev_beta
      | ev_pure $C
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
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ($C).readReg _)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact ($C).choose _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact ($C).memRead _)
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

/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "prop_prims " term:max : tactic
macro_rules
  | `(tactic| prop_prims $C) => `(tactic| first
      | exact ($C).readReg _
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
      | exact ($C).memRead _
      | exact memWriteG $C _
      | exact writeBytesG $C _ _ _
      | exact ($C).writeByte _ _)

open Lean Elab Command Meta in
/-- Prove `pfx.f : ∀ xs, holds (f xs)` for the monadic functions among `names`, in order. -/
meta def propGenNames (label : MessageData) (names : Array Name) (holds pfx : Ident)
    (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) : CommandElabM Unit := do
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  -- PROP_GEN_SLOW_MS=<ms>: print each function's start and any that takes at least <ms> (stderr, live)
  let slowMs? := (← IO.getEnv "PROP_GEN_SLOW_MS").bind String.toNat?
  for n in names do
    unless ← isMonadicFn n do continue
    let lem := pfx.getId.eraseMacroScopes ++ n
    if (← getEnv).contains lem then continue
    let fn : TSyntax `ident := mkCIdent n
    let ln : TSyntax `ident := mkIdent (`_root_ ++ lem)
    let stx ← `(command|
      set_option Elab.async false in
      set_option maxRecDepth 100000 in
      set_option maxHeartbeats 200000 in
      set_option synthInstance.maxHeartbeats 200000 in
      set_option synthInstance.maxSize 4096 in
      theorem $ln : prop_stmt% @$fn @$holds := by
        intros
        -- a well-founded definition (`f._unary`): expand to its `WellFounded.Nat.fix` (natFixG) instead of its
        -- equation lemma, whose right side calls `f._unary` again
        first | (delta $fn:ident; ev_head WellFounded.Nat.fix) | (delta $fn:ident; ev_head_unary) | unfold $fn:ident
        ($tac)
        done)
    let before := (← get).messages.toList.length
    let t0 ← IO.monoMsNow
    if slowMs?.isSome then IO.eprintln s!"[prop_gen] start {n}"
    -- no info trees: they would accumulate over the whole batch (GiBs of working set) and are only
    -- used for editor hovers
    withEnableInfoTree false (elabCommand stx)
    if let some ms := slowMs? then
      let dt := (← IO.monoMsNow) - t0
      if dt ≥ ms then IO.eprintln s!"[prop_gen] {n} {dt} ms"
    let msgs := (← get).messages.toList.drop before
    let badAxioms ← if (← getEnv).contains lem then
        liftCoreM do
          let ax ← Lean.collectAxioms lem
          return ax.any (fun x => !([``propext, ``Classical.choice, ``Quot.sound].contains x))
      else pure true
    if msgs.any (·.severity == .error) || badAxioms then
      failed := failed.push n
    else
      ok := ok + 1
  if failed.isEmpty then
    logInfo m!"{label}: proved {ok}; failed 0"
  else
    logError m!"{label}: proved {ok}; failed {failed.size}: {failed.toList.take 40}"

open Lean Elab Command Meta in
/-- The generator core: prove `pfx.f : ∀ xs, holds (f xs)` for the monadic Sail functions at positions `[lo, hi)` of the
callee-first order of `root`'s call graph. -/
meta def propGenRun (root holds pfx : Ident) (tac : TSyntax ``Lean.Parser.Tactic.tacticSeq) (lo : Nat)
    (hiOpt : Option Nat) : CommandElabM Unit := do
  let order := callOrder (← getEnv) root.getId
  let hi := (hiOpt.getD order.size).min order.size
  propGenNames m!"#prop_gen {root.getId} [{lo}:{hi}] of {order.size}" (order.extract lo hi) holds pfx tac

open Lean Elab Command in
/-- Prove `pfx.f : ∀ xs, holds (f xs)` (`holds` a base property such as `EvFree`) for every monadic Sail function reachable from `root`, callees first. -/
elab "#prop_gen " root:ident holds:ident pfx:ident " by " tac:tacticSeq : command =>
  propGenRun root holds pfx tac 0 none

open Lean Elab Command in
/-- `#prop_gen` over positions `[lo, hi)` of the callee-first order (chunked generation over consecutive
modules, each importing the previous). -/
elab "#prop_gen_slice " root:ident holds:ident pfx:ident lo:num hi:num " by " tac:tacticSeq : command =>
  propGenRun root holds pfx tac lo.getNat (some hi.getNat)

open Lean Elab Command in
/-- Part `part` of stage `stage` of `#prop_gen_plan root small big`: the monadic functions of the stage's
levels, callee-first; a split level is dealt round-robin over its parts. Every callee lemma comes from a
lower level, so the module needs only the modules of earlier stages. -/
elab "#prop_gen_stage " root:ident holds:ident pfx:ident small:num big:num stage:num part:num " by "
    tac:tacticSeq : command => do
  let (levels, plan) ← rootPlan root.getId small.getNat big.getNat
  let some (lo, hi, parts) := plan[stage.getNat]? | throwError "#prop_gen_stage: no stage {stage.getNat}"
  unless part.getNat < parts do throwError "#prop_gen_stage: stage {stage.getNat} has {parts} parts"
  let mut rank : Std.HashMap Nat Nat := {}
  let mut names : Array Name := #[]
  for (n, l) in levels do
    if l < lo || l > hi then continue
    let r := rank.getD l 0
    rank := rank.insert l (r + 1)
    if r % parts == part.getNat then names := names.push n
  propGenNames m!"#prop_gen_stage {root.getId} stage {stage.getNat} (levels {lo}..{hi}) part {part.getNat}/{parts}"
    names holds pfx tac

end IsaWitness.Std.Kit.Closure
