module
public import IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
public import IsaWitness.Forms.Kit.Raises.Data
import all IsaWitness.Forms.Kit.Raises.Fp.Safe.Safe
meta import Lean.Elab.Tactic
/-! Port of v10 `UserView.Decode.Forms.Internal.ScalarFpRoundRaises` into the raises kit (D694). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Forms.Impl.Forms.ScalarFP IsaWitness.Forms.Impl

namespace IsaWitness.Forms.Kit.Raises.Fp.Safety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem earlySafeRaises_bind {r α β : Type} (m : Early r α) (k : α → Early r β)
    (first : SafeRaises m.run) (rest : ∀ a, SafeRaises (k a).run) :
    SafeRaises (m >>= k).run := by
  change SafeRaises (m.run >>= fun result => match result with
    | .ok v => (k v).run
    | .error e => pure (.error e))
  apply safeRaises_bind _ _ first
  intro result
  cases result with
  | ok v => exact rest v
  | error e => exact True.intro

theorem earlySafeRaises_map {r α β : Type} (f : α → β) (m : Early r α)
    (checked : SafeRaises m.run) : SafeRaises (f <$> m).run := by
  change SafeRaises (m >>= fun a => pure (f a)).run
  exact earlySafeRaises_bind _ _ checked (fun _ => True.intro)

theorem earlySafeRaises_lift {r α : Type} (m : Effects α) (checked : SafeRaises m) :
    SafeRaises (Early.lift (result := r) m).run := safeRaises_map _ _ checked

theorem earlySafeRaises_close {r : Type} (m : Early r r) (checked : SafeRaises m.run) :
    SafeRaises (Early.close m) := by
  unfold Early.close
  apply safeRaises_bind _ _ checked
  intro result
  cases result <;> exact True.intro
theorem earlyPure_safe {r α : Type} (a : α) :
    SafeRaises (pure a : Early r α).run := True.intro

theorem earlyExit_safe {r α : Type} (a : r) :
    SafeRaises (Early.exit a : Early r α).run := True.intro

theorem earlySafeRaises_ite {r α : Type} (condition : Prop) [Decidable condition]
    (yes no : Early r α) (thenSafe : SafeRaises yes.run) (elseSafe : SafeRaises no.run) :
    SafeRaises (if condition then yes else no).run := by
  by_cases h : condition
  · simpa only [h, ↓reduceIte] using thenSafe
  · simpa only [h, ↓reduceIte] using elseSafe

theorem earlySafeRaises_dite {r α : Type} (condition : Prop) [Decidable condition]
    (yes : condition → Early r α) (no : ¬ condition → Early r α)
    (thenSafe : ∀ h, SafeRaises (yes h).run) (elseSafe : ∀ h, SafeRaises (no h).run) :
    SafeRaises (if h : condition then yes h else no h).run := by
  by_cases h : condition
  · simpa only [h, ↓reduceDIte] using thenSafe h
  · simpa only [h, ↓reduceDIte] using elseSafe h

open Lean Elab Tactic Meta in
local elab "fp_round_safe_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    let binder := t.bindingDomain!
    if binder.isAppOf ``Prod then
      evalTactic (← `(tactic| intro pair; rcases pair with ⟨left, right⟩))
    else
      evalTactic (← `(tactic| intro))
    return
  if t.isConstOf ``True then
    evalTactic (← `(tactic| exact True.intro))
    return
  unless t.isAppOf ``SafeRaises do throwError "unexpected round obligation"
  let e := t.appArg!
  let early := e.isAppOf ``ExceptT.run
  let action := if early then e.appArg! else e
  let action := action.consumeMData.headBeta
  let focused (new : Expr) : TacticM Unit := do
    let e' := if early then e.appFn!.app new else new
    replaceMainGoal [← g.replaceTargetDefEq (t.appFn!.app e')]
  match action with
  | .letE _ _ value body _ => focused (body.instantiate1 value); return
  | .fvar id =>
    let decl ← id.getDecl
    if let some value := decl.value? then
      focused value
      return
  | _ => pure ()
  match action.getAppFn with
  | .const head _ =>
    if head == ``Bind.bind || head == ``ExceptT.bind ||
        head == ``IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.bind then
      if early then evalTactic (← `(tactic| apply earlySafeRaises_bind))
      else evalTactic (← `(tactic| apply safeRaises_bind))
    else if head == ``Functor.map || head == ``ExceptT.map then
      if early then evalTactic (← `(tactic| apply earlySafeRaises_map))
      else evalTactic (← `(tactic| apply safeRaises_map))
    else if head == ``Pure.pure || head == ``ExceptT.pure ||
        head == ``IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.pure then
      if early then evalTactic (← `(tactic| exact earlyPure_safe _))
      else evalTactic (← `(tactic| exact True.intro))
    else if head == ``Early.exit then
      evalTactic (← `(tactic| exact earlyExit_safe _))
    else if head == ``Early.lift then
      evalTactic (← `(tactic| apply earlySafeRaises_lift))
    else if head == ``ExceptT.mk && early then
      replaceMainGoal [← g.replaceTargetDefEq (t.appFn!.app action.appArg!)]
    else if head == ``ite && early then evalTactic (← `(tactic| apply earlySafeRaises_ite))
    else if head == ``dite && early then evalTactic (← `(tactic| apply earlySafeRaises_dite))
    else if head == ``ite || head == ``dite || head.toString.contains ".match_" then
      evalTactic (← `(tactic| split))
    else
      evalTactic (← `(tactic| (
        simp (config := {failIfUnchanged := true}) only [SafeRaises,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.signal,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.alternateFP,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.markTinyRound,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.markUnderflow,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.ask,
          IsaWitness.Forms.Impl.Forms.ScalarFP.Effects.sample])))
  | .lam .. => focused action
  | _ => throwError "round effect head needs an explicit rule"

theorem round_safe {real : Type} [SailReal real] [SailReal.Laws real] (fmt : Format) (value : real) (input : RoundInput value)
    (ctrl : BitVec 64) (mode : FPRounding) (except : Bool) :
    SafeRaises (round fmt value input ctrl mode except) := by
  unfold round roundEarly
  apply earlySafeRaises_close
  repeat' fp_round_safe_step


end IsaWitness.Forms.Kit.Raises.Fp.Safety
end
