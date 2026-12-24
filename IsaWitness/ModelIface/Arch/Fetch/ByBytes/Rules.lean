/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CS.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public meta import Lean

/-!
# Fetch by bytes, 1: programs that leave the memory unchanged

`ClosedRO` is `ClosedCS` (`Core.P.Model.Closure.CS`) without its field for `writeByte`. Its rules
and its tactics (`ro_heads`, `ro_prims`) are copied from there; the two rules that need `writeByte`
are left out. So the property may be false for a memory write, and the tactic then fails at every
function that writes. `MemKeep` is such a property: the program ends with the memory it started
with.

`SourceLoopFrames` is imported for the induction principle of the `IntRange` loop. Without it Lean
generates the principle here a second time, and then this module cannot be imported together with
`Closure.Core`. `Release.Export.KernelReturn` imports both, so its build tests this.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.FetchByBytes
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M goalProgram)

/-- A property of programs that holds for the primitives other than `writeByte` and is kept by the
ways to combine programs. -/
structure ClosedRO (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event), P (PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel), P (PreSail.chooseAt q l : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (PreSail.sail_mem_read req : M _)
  tryCatch : ∀ {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α), P p → (∀ e, P (h e)) →
    P (EStateM.tryCatch p h : M α)
section Generic
variable {P : ∀ {α : Type}, M α → Prop} (C : ClosedRO P)
include C

theorem sailTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p) (hh : ∀ u, P (h
    u)) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : M α) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  exact C.tryCatch _ _ hp (fun e => by cases e <;> first | exact hh _ | exact C.throw _)

/-- Well-founded recursion on a `Nat` measure (`f._unary` of a Sail function with `termination_by`):
the
property holds for the fixpoint if each unfolding step keeps it given it for every recursive call.
-/
theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → M β) → M β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → M β), (∀ y hy, P (rec y hy)) → P (F x rec))
        (x : α) :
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
theorem armTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p) (hh : ∀ u, P (h
    u)) :
    P (ArmFull.sailTryCatch p h : M α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchG C p h hp hh

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : M α) (hp : P p) (hq : P q) :
    P (@ite _ c inst p q) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp
  · rw [ite_eq_right hc]; exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → M α) (q : ¬ c → M α)
    (hp : ∀ h, P (p h)) (hq : ∀ h, P (q h)) : P (@dite _ c inst p q) := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact hp hc
  · rw [dite_eq_right hc]; exact hq hc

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

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε M α) (hp : P p.run) (hq :
    P q.run) :
    P (@ite _ c inst p q).run := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hp
  · rw [ite_eq_right hc]; exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε M α) (q : ¬ c →
    ExceptT ε M α)
    (hp : ∀ h, P (p h).run) (hq : ∀ h, P (q h).run) : P (@dite _ c inst p q).run := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact hp hc
  · rw [dite_eq_right hc]; exact hq hc

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε M α) (hx : P x.run) : P (f <$> x).run := by
  show P (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine C.bind _ _ hx (fun r => ?_)
  cases r <;> exact C.pure _

theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α) (hm :
    P m.run) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine C.bind _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact C.throw _
  · exact C.pure _
  · exact C.pure _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : P (ExceptT.run m)) : P (ArmFull.SailME.run
    m) := by
  unfold ArmFull.SailME.run
  exact runME C m hm

theorem throwSME {ε α : Type} (e : ε) : P (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε
    α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact C.pure _

/-! ### Library functions built from the primitives -/

theorem assertG (b : Bool) (msg : String) : P (Sail.ConcurrencyInterfaceV1.PreSail.assert b msg : M
    Unit) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.assert
  cases b
  · exact C.throw _
  · exact C.pure _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at l xs : M α) := by
  cases xs with
  | nil => exact C.throw _
  | cons a rest =>
    show P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt (.fin rest.length) l >>= fun idx =>
        pure ((a :: rest).get idx))
    exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at l lo hi : M Int) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at
  refine iteG C _ _ _ ?_ (C.throw _)
  exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem forMG {β : Type} (l : List β) (f : β → M PUnit) (hf : ∀ b, P (f b)) : P (List.forM l f) :=
    by
  induction l with
  | nil => exact C.pure _
  | cons b bs ih => exact C.bind _ _ (hf b) (fun _ => ih)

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
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hmem]
    refine C.bind _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hmem]; exact C.pure _

theorem intLoopE {ε β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → ExceptT ε M
    (ForInStep β))
    (hf : ∀ i h b, P (f i h b).run) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left hmem]
    refine bindE C _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureE C _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right hmem]; exact pureE C _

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

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) : P (ArmFull.undefined_real_at (R := R) l ()
    : M R) := by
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

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE C _ _ (hf _) (fun x =>
        bindE C _ _ (hc x) (fun _ => iteE C _ _ _ (pureE C _) (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a)) : P (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG C
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact C.bind _ _ (hc _) (fun _ => iteG C _ _ _ (C.bind _ _ (hf _) (fun y => ih y)) (C.pure _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE C _ _ (hc _) (fun _ =>
        iteE C _ _ _ (bindE C _ _ (hf _) (fun y => ih y)) (pureE C _))

end Generic

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after
a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but
the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "ro_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``ClosedRO 1 do throwError "not a ClosedRO proof"
  let pf := mkAppN (mkConst ``ClosedRO.pure) #[cTy.appArg!, cE, p.getArg! 2, p.getArg! 3]
  g.assign pf
  replaceMainGoal []

set_option hygiene false in
/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "ro_heads " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| ro_heads $C) => `(tactic| first
      | ev_beta
      | ro_pure $C
      | ev_jp
      | ev_hyp
      | (ev_head Bind.bind; refine ($C).bind _ _ ?_ (fun _ => ?_))
      | (ev_head ite; refine IsaWitness.Std.FetchByBytes.iteG $C _ _ _ ?_ ?_)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch;
         refine IsaWitness.Std.FetchByBytes.sailTryCatchG $C _ _ ?_
           (fun _ => ?_))
      | (ev_head ArmFull.sailTryCatch;
         refine IsaWitness.Std.FetchByBytes.armTryCatchG $C _ _ ?_ (fun _ => ?_))
      | (ev_head WellFounded.Nat.fix;
         refine IsaWitness.Std.FetchByBytes.natFixG $C _ _ (fun _ _ _ => ?_) _)
      | (ev_head dite;
         refine IsaWitness.Std.FetchByBytes.diteG $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head Functor.map; refine IsaWitness.Std.FetchByBytes.mapG $C _ _ ?_)
      | (ev_head Pure.pure; exact ($C).pure _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact ($C).readReg _)
      | (ev_head EStateM.throw; exact ($C).throw _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact ($C).logEvent _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact ($C).occLabel _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact ($C).chooseAt _ _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact ($C).memRead _)
      | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run;
         refine IsaWitness.Std.FetchByBytes.runME $C _ ?_)
      | (ev_head Eq.ndrec_symm; refine IsaWitness.Std.FetchByBytes.ndrecG $C _ _ ?_)
      | (ev_head run Bind.bind; refine IsaWitness.Std.FetchByBytes.bindE $C _ _ ?_ (fun _ => ?_))
      | (ev_head run ite; refine IsaWitness.Std.FetchByBytes.iteE $C _ _ _ ?_ ?_)
      | (ev_head run dite;
         refine IsaWitness.Std.FetchByBytes.diteE $C _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run Pure.pure; exact IsaWitness.Std.FetchByBytes.pureE $C _)
      | (ev_head run MonadExcept.throw; exact IsaWitness.Std.FetchByBytes.throwE $C _)
      | (ev_head run MonadExceptOf.throw; exact IsaWitness.Std.FetchByBytes.throwE $C _)
      | (ev_head run ExceptT.lift; refine IsaWitness.Std.FetchByBytes.liftE $C _ ?_)
      | (ev_head run MonadLiftT.monadLift; refine IsaWitness.Std.FetchByBytes.monadLiftE $C _ ?_)
      | (ev_head run MonadLift.monadLift; refine IsaWitness.Std.FetchByBytes.monadLiftE $C _ ?_)
      | (ev_head run liftM; refine IsaWitness.Std.FetchByBytes.monadLiftE $C _ ?_)
      | (ev_head run Functor.map; refine IsaWitness.Std.FetchByBytes.mapE $C _ _ ?_)
      | (ev_head run ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.FetchByBytes.untilE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.FetchByBytes.whileE $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailUntilFuelM;
         refine IsaWitness.Std.FetchByBytes.untilG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head ArmFull.sailWhileFuelM;
         refine IsaWitness.Std.FetchByBytes.whileG $C _ _ _ _ (fun _ => ?_) (fun _ => ?_))
      | (ev_head run ForIn.forIn;
          first | refine IsaWitness.Std.FetchByBytes.forInIntE $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.FetchByBytes.forInListE $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_head ForIn.forIn;
          first | refine IsaWitness.Std.FetchByBytes.forInIntG $C _ _ _ (fun _ _ => ?_)
                | refine IsaWitness.Std.FetchByBytes.forInListG $C _ _ _
                                                                (fun _ _ => ?_))
      | (ev_casesOn)
      | (ev_cases)
      | (ev_head ArmFull.SailME.run; refine IsaWitness.Std.FetchByBytes.runSME $C _ ?_)
      | (ev_head run ArmFull.SailME.throw; exact IsaWitness.Std.FetchByBytes.throwSME $C _)
      | ev_asrun)

set_option hygiene false in
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "ro_prims " term:max : tactic

set_option hygiene false in
macro_rules
  | `(tactic| ro_prims $C) => `(tactic| first
      | exact ($C).readReg _
      | exact ($C).logEvent _
      | exact ($C).occLabel _
      | exact ($C).chooseAt _ _
      | exact ($C).throw _
      | exact ($C).pure _
      | exact IsaWitness.Std.FetchByBytes.assertG $C _ _
      | exact IsaWitness.Std.FetchByBytes.pickG $C _ _
      | exact IsaWitness.Std.FetchByBytes.rangeG $C _ _ _
      | exact IsaWitness.Std.FetchByBytes.realG $C _
      | exact IsaWitness.Std.FetchByBytes.sqrtG $C _
      | exact ($C).memRead _)

/-- The memory after a run. -/
def memOf {ε α : Type} : EStateM.Result ε St α → Std.ExtHashMap Nat (BitVec 8)
  | .ok _ t => t.mem
  | .error _ t => t.mem

/-- The program never changes the memory. -/
@[irreducible] def MemKeep {α : Type} (x : M α) : Prop := ∀ s, memOf (x s) = s.mem
theorem MemKeep.of {α : Type} {x : M α} (h : ∀ s, memOf (x s) = s.mem) : MemKeep x := by
  unfold MemKeep; exact h

theorem MemKeep.at {α : Type} {x : M α} (h : MemKeep x) (s : St) : memOf (x s) = s.mem := by
  unfold MemKeep at h; exact h s

theorem writeRegK {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α) :
    MemKeep (writeReg r v : M PUnit) := .of fun _ => rfl

theorem bindK {α β : Type} (p : M α) (f : α → M β) (hp : MemKeep p)
    (hf : ∀ a, MemKeep (f a)) : MemKeep (p >>= f) := by
  refine .of fun s => ?_
  change memOf (EStateM.bind p f s) = _
  have h := hp.at s
  unfold EStateM.bind
  cases e : p s with
  | ok a t => rw [e] at h; exact ((hf a).at t).trans h
  | error x t => rw [e] at h; exact h

theorem readBytesK (n a : Nat) :
    MemKeep (PreSail.readBytes n a : M (BitVec (8 * n) × Option Bool)) := by
  refine .of fun s => ?_
  rcases PreSail.readBytes_state (ue := ArmFull.exception) n a s with
    ⟨v, h⟩ | ⟨e, h⟩ <;> rw [h] <;> rfl

theorem memClosed : ClosedRO @MemKeep where
  pure _ := .of fun _ => rfl
  bind := bindK
  throw _ := .of fun _ => rfl
  readReg _ := .of fun _ => rfl
  logEvent _ := .of fun _ => rfl
  occLabel _ := .of fun _ => rfl
  chooseAt _ _ := .of fun _ => rfl
  memRead req := by
    unfold PreSail.sail_mem_read
    exact bindK _ _ (.of fun _ => rfl) fun _ => bindK _ _ (readBytesK _ _) fun _ => .of fun _ => rfl
  tryCatch p h hp hh := by
    refine .of fun s => ?_
    change memOf (EStateM.tryCatch p h s) = _
    have k := hp.at s
    unfold EStateM.tryCatch
    cases e : p s with
    | ok a t => rw [e] at k; exact k
    | error x t => rw [e] at k; exact ((hh x).at t).trans k

set_option hygiene false in
/-- `MemKeep` by the shape of the program and the facts `Keep.f` about its callees. -/
macro "mem_free" : tactic => `(tactic| repeat' (first
  | ev_abs_cs_let_beta
  | ro_heads IsaWitness.Std.FetchByBytes.memClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
      exact IsaWitness.Std.FetchByBytes.writeRegK _ _)
  | (ev_head ArmFull.writeReg;
      exact IsaWitness.Std.FetchByBytes.writeRegK _ _)
  | ev_known_cs_inst IsaWitness.Std.FetchByBytes.Keep
  | ro_prims IsaWitness.Std.FetchByBytes.memClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.FetchByBytes
end
