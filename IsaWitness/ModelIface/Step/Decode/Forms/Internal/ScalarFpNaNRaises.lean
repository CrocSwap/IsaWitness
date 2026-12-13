/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpUnpackRaises
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundRaises
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpSafeRaises
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
meta import Lean.Elab.Tactic
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode.ScalarFpSafety
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem defaultNaN_safe (fmt : Format) (ctrl : BitVec 64) :
    SafeRaises (defaultNaN fmt ctrl) := fun _ => True.intro

theorem valueRaises_ite {α : Type} (condition : Prop) [Decidable condition]
    (yes no : Effects α) (thenSafe : SafeRaises yes) (elseSafe : SafeRaises no) :
    SafeRaises (if condition then yes else no) := by
  by_cases h : condition
  · simpa only [h, ↓reduceIte] using thenSafe
  · simpa only [h, ↓reduceIte] using elseSafe

theorem valueRaises_dite {α : Type} (condition : Prop) [Decidable condition]
    (yes : condition → Effects α) (no : ¬ condition → Effects α)
    (thenSafe : ∀ h, SafeRaises (yes h)) (elseSafe : ∀ h, SafeRaises (no h)) :
    SafeRaises (if h : condition then yes h else no h) := by
  by_cases h : condition
  · simpa only [h, ↓reduceDIte] using thenSafe h
  · simpa only [h, ↓reduceDIte] using elseSafe h

open Lean Elab Tactic Meta in
elab "fp_value_safe_step" : tactic => withMainContext do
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
  unless t.isAppOf ``SafeRaises do throwError "unexpected arithmetic effect obligation"
  let e := t.appArg!.consumeMData.headBeta
  let focused (new : Expr) : TacticM Unit := do
    replaceMainGoal [← g.replaceTargetDefEq (t.appFn!.app new)]
  match e with
  | .letE _ _ value body _ => focused (body.instantiate1 value); return
  | .fvar id =>
    let decl ← id.getDecl
    if let some value := decl.value? then
      focused value
      return
  | _ => pure ()
  match e.getAppFn with
  | .const head _ =>
    if head == ``Bind.bind || head == ``IsaWitness.Std.Forms.ScalarFP.Effects.bind then
      evalTactic (← `(tactic| apply safeRaises_bind))
    else if head == ``Functor.map then
      evalTactic (← `(tactic| apply safeRaises_map))
    else if head == ``Pure.pure || head == ``IsaWitness.Std.Forms.ScalarFP.Effects.pure then
      evalTactic (← `(tactic| exact True.intro))
    else if head == ``IsaWitness.Std.Forms.ScalarFP.Effects.refineResult then
      evalTactic (← `(tactic| apply safeRaises_refine))
    else if head == ``ite then evalTactic (← `(tactic| apply valueRaises_ite))
    else if head == ``dite then evalTactic (← `(tactic| apply valueRaises_dite))
    else if head.toString.contains ".match_" then evalTactic (← `(tactic| split))
    else if head == ``round then evalTactic (← `(tactic| exact round_safe _ _ _ _ _ _))
    else if head == ``unpack then evalTactic (← `(tactic| exact unpack_safe _ _ _))
    else if head == ``unpackWithExceptions then evalTactic
        (← `(tactic| exact unpackWithExceptions_safe _ _ _ _))
    else if head == ``defaultNaN then evalTactic (← `(tactic| exact defaultNaN_safe _ _))
    else if head == ``processDenorms then evalTactic (← `(tactic| exact denorms_safe _ _ _ _))
    else
      evalTactic (← `(tactic| (
        simp (config := {failIfUnchanged := true}) only [SafeRaises,
          IsaWitness.Std.Forms.ScalarFP.Effects.signal,
          IsaWitness.Std.Forms.ScalarFP.Effects.alternateFP,
          IsaWitness.Std.Forms.ScalarFP.Effects.markTinyRound,
          IsaWitness.Std.Forms.ScalarFP.Effects.markUnderflow,
          IsaWitness.Std.Forms.ScalarFP.Effects.ask,
          IsaWitness.Std.Forms.ScalarFP.Effects.sample])))
  | .lam .. => focused e
  | _ => throwError "arithmetic effect head needs an explicit rule"
private theorem processNaN_safe (fmt : Format) (op : BitVec fmt.bits) (ctrl : BitVec 64)
    (fpexc : Bool) (kind : FPType) (valid : IsNaN kind) :
    SafeRaises (processNaN fmt op ctrl fpexc kind valid) := by
  unfold processNaN
  iterate 70 (try first | exact defaultNaN_safe _ _ | fp_value_safe_step)

theorem processNaNs_safe (fmt : Format) (a b : FPType)
    (op1 op2 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (processNaNs fmt a b op1 op2 ctrl fpexc) := by
  unfold processNaNs
  iterate 140 (try first | exact processNaN_safe _ _ _ _ _ _ | fp_value_safe_step)

theorem processNaNs3_safe (fmt : Format) (a b c : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (ctrl : BitVec 64) (fpexc : Bool) :
    SafeRaises (processNaNs3 fmt a b c op1 op2 op3 ctrl fpexc) := by
  unfold processNaNs3
  iterate 160 (try first | exact processNaN_safe _ _ _ _ _ _ | fp_value_safe_step)

theorem processDenorms3_safe (fmt : Format) (a b c : FPType) (ctrl : BitVec 64) :
    SafeRaises (processDenorms3 fmt a b c ctrl) := by
  unfold processDenorms3
  repeat' fp_value_safe_step


end IsaWitness.Std.UserView.Decode.ScalarFpSafety
end
