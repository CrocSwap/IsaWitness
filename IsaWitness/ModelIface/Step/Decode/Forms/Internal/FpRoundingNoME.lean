/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME

import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.UserView
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Effects
theorem earlyRaises_bind {r α β : Type} (m : Early r α) (k : α → Early r β)
    (first : RaisesNoSee m.run) (rest : ∀ a, RaisesNoSee (k a).run) :
    RaisesNoSee (m >>= k).run := by
  change RaisesNoSee (m.run >>= fun result => match result with
    | .ok v => (k v).run
    | .error e => pure (.error e))
  apply raisesNoSee_bind _ _ first
  intro result
  cases result with
  | ok v => exact rest v
  | error e => exact True.intro

theorem earlyRaises_map {r α β : Type} (f : α → β) (m : Early r α)
    (checked : RaisesNoSee m.run) : RaisesNoSee (f <$> m).run := by
  change RaisesNoSee (m >>= fun a => pure (f a)).run
  exact earlyRaises_bind _ _ checked (fun _ => True.intro)

theorem earlyRaises_lift {r α : Type} (m : Effects α) (checked : RaisesNoSee m) :
    RaisesNoSee (Early.lift (result := r) m).run := raisesNoSee_map _ _ checked

theorem earlyRaises_close {r : Type} (m : Early r r) (checked : RaisesNoSee m.run) :
    RaisesNoSee (Early.close m) := by
  unfold Early.close
  apply raisesNoSee_bind _ _ checked
  intro result
  cases result <;> exact True.intro

end Effects

open Effects (RaisesNoSee raisesNoSee_pure raisesNoSee_bind raisesNoSee_map raisesNoSee_refine
  earlyRaises_bind earlyRaises_map earlyRaises_lift earlyRaises_close)

private theorem earlyPure_raises {r α : Type} (a : α) :
    RaisesNoSee (pure a : Early r α).run := True.intro

private theorem earlyExit_raises {r α : Type} (a : r) :
    RaisesNoSee (Early.exit a : Early r α).run := True.intro

private theorem earlyRaises_ite {r α : Type} (condition : Prop) [Decidable condition]
    (yes no : Early r α) (thenSafe : RaisesNoSee yes.run) (elseSafe : RaisesNoSee no.run) :
    RaisesNoSee (if condition then yes else no).run := by
  by_cases h : condition
  · simpa only [h, ↓reduceIte] using thenSafe
  · simpa only [h, ↓reduceIte] using elseSafe

private theorem earlyRaises_dite {r α : Type} (condition : Prop) [Decidable condition]
    (yes : condition → Early r α) (no : ¬ condition → Early r α)
    (thenSafe : ∀ h, RaisesNoSee (yes h).run) (elseSafe : ∀ h, RaisesNoSee (no h).run) :
    RaisesNoSee (if h : condition then yes h else no h).run := by
  by_cases h : condition
  · simpa only [h, ↓reduceDIte] using thenSafe h
  · simpa only [h, ↓reduceDIte] using elseSafe h

open Lean Elab Tactic Meta in
local elab "fp_round_step" : tactic => withMainContext do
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
  unless t.isAppOf ``RaisesNoSee do throwError "unexpected round obligation"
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
        head == ``IsaWitness.Std.Forms.ScalarFP.Effects.bind then
      if early then evalTactic (← `(tactic| apply earlyRaises_bind))
      else evalTactic (← `(tactic| apply raisesNoSee_bind))
    else if head == ``Functor.map || head == ``ExceptT.map then
      if early then evalTactic (← `(tactic| apply earlyRaises_map))
      else evalTactic (← `(tactic| apply raisesNoSee_map))
    else if head == ``Pure.pure || head == ``ExceptT.pure ||
        head == ``IsaWitness.Std.Forms.ScalarFP.Effects.pure then
      if early then evalTactic (← `(tactic| exact earlyPure_raises _))
      else evalTactic (← `(tactic| exact True.intro))
    else if head == ``Early.exit then
      evalTactic (← `(tactic| exact earlyExit_raises _))
    else if head == ``Early.lift then
      evalTactic (← `(tactic| apply earlyRaises_lift))
    else if head == ``ExceptT.mk && early then
      replaceMainGoal [← g.replaceTargetDefEq (t.appFn!.app action.appArg!)]
    else if head == ``ite && early then evalTactic (← `(tactic| apply earlyRaises_ite))
    else if head == ``dite && early then evalTactic (← `(tactic| apply earlyRaises_dite))
    else if head == ``ite || head == ``dite || head.toString.contains ".match_" then
      evalTactic (← `(tactic| split))
    else
      evalTactic (← `(tactic| (
        simp (config := {failIfUnchanged := true}) only [RaisesNoSee,
          IsaWitness.Std.Forms.ScalarFP.Effects.signal,
          IsaWitness.Std.Forms.ScalarFP.Effects.alternateFP,
          IsaWitness.Std.Forms.ScalarFP.Effects.markTinyRound,
          IsaWitness.Std.Forms.ScalarFP.Effects.markUnderflow,
          IsaWitness.Std.Forms.ScalarFP.Effects.ask,
          IsaWitness.Std.Forms.ScalarFP.Effects.sample])))
  | .lam .. => focused action
  | _ => throwError "round effect head needs an explicit rule"

theorem round_raises {real : Type} [SailReal real] [SailReal.Laws real] (fmt : Format)
    (value : real) (input : RoundInput value)
    (ctrl : BitVec 64) (mode : FPRounding) (except : Bool) :
    RaisesNoSee (round fmt value input ctrl mode except) := by
  unfold round roundEarly
  apply earlyRaises_close
  repeat' fp_round_step

end IsaWitness.Std.UserView.Decode
end
