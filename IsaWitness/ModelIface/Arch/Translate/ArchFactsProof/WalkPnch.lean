/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Eval
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Tac
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.Det
import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# Without FEAT_THE the stage 1 walk does not use PnCH

`cfgAt` makes no claim unless the walk parameter `pnch` is 0. The model reads `TCR2_ELx.PnCH` only
with FEAT_THE and otherwise uses 0, so on a core without FEAT_THE this check always passes. No
statement about `TCR2_ELx` is needed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

omit hMF in
/-- Every value `m` returns from a state with the registers of `s0` satisfies `P`. -/
private def OkV {α : Type} (m : SailM α) (s0 : State) (P : α → Prop) : Prop :=
  ∀ t v u, t.regs = s0.regs → m t = .ok v u → P v

omit hMF in
private theorem OkV.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : α → Prop}
    {P : β → Prop} (hx : OkR x s0 Q) (hf : ∀ a, Q a → OkV (f a) s0 P) : OkV (x >>= f) s0 P := by
  intro t v u ht hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    obtain ⟨hs1, hq⟩ := hx _ _ _ ht h1
    exact hf a hq _ _ _ hs1 hr
  · cases hr

omit hMF in
private theorem OkV.ofAll {α : Type} {x : SailM α} {s0 : State} {P : α → Prop} (h : OkAll x P) :
    OkV x s0 P := fun t v u _ hr => h t v u hr

omit hMF in
private theorem OkV.runVal {α : Type} {m : SailM α} {s : State} {P : α → Prop} (h : OkV m s P)
    {v : α} (hv : runVal m s = some v) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · rename_i w u hr; cases hv; exact h _ _ _ rfl hr
  · cases hv

/-- The model's FEAT_THE query returns the feature bit. -/
theorem the_eval (s0 : State) : EvalTo (HaveTHExt ()) s0 (featureAt s0.regs .FEAT_THE) := by
  unfold featureAt HaveTHExt IsFeatureImplemented; eval_tac

omit hMF in
/-- The guard of the PnCH read is false when the FEAT_THE query returns false. -/
private theorem guard_false {s0 : State} (d : Bool) (y : SailM Bool)
    (hT : EvalTo (HaveTHExt ()) s0 false) :
    EvalTo (do
      if ((← do (pure ((← do (HaveTHExt ())) && (d : Bool)))) : Bool)
      then (do y) else (pure false) : SailM Bool) s0 false := by
  intro t ht
  obtain ⟨u, h1, g⟩ := hT t ht
  exact ⟨u, by simp [Bind.bind, EStateM.bind, h1, Pure.pure, EStateM.pure], g⟩

open Lean Elab Tactic in
private meta partial def headOf (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ v b _ => headOf (b.instantiate1 v)
  | e => e

open Lean Elab Tactic in
/-- Frame one step in front of the FEAT_THE guard. Its value is not used. -/
elab "pnch_prefix_step" : tactic => withMainContext do
  let m := headOf (← instantiateMVars (← getMainTarget)).getAppArgs[1]!
  unless m.isAppOf ``Bind.bind do throwError "expected a bind"
  if (m.getAppArgs[4]!.find? (·.isConstOf ``HaveTHExt)).isSome then
    throwError "reached the FEAT_THE guard"
  evalTactic (← `(tactic| refine OkV.bind (Q := fun _ => True) ?_ (fun _ _ => ?_)))
  let rest ← getGoals
  match rest with
  | g :: gs =>
    setGoals [g]
    evalTactic (← `(tactic| first
      | exact OkR.ofDetH (R := fun _ _ => True) (by det_tac)
      | exact (OkR.readReg _).mono fun _ _ => trivial
      | exact undefS1TTW_ok _ _
      | (okr_tac; all_goals exact trivial)))
    unless (← getGoals).isEmpty do throwError "unframed step {m.getAppArgs[4]!.getAppFn}"
    setGoals gs
  | [] => throwError "no goals"

open Lean Elab Tactic in
/-- Every step after the PnCH block keeps `pnch = 0`. -/
elab "pnch_keep_step" : tactic => withMainContext do
  let m := headOf (← instantiateMVars (← getMainTarget)).getAppArgs[1]!
  if m.isAppOf ``Bind.bind then
    if m.getAppArgs[2]!.isConstOf ``S1TTWParams then
      evalTactic (← `(tactic| refine OkAll.bind' (Q := fun w => w.pnch = 0#1) ?_ (fun _ h => ?_)))
    else
      evalTactic (← `(tactic| refine OkAll.bind fun _ => ?_))
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| apply OkAll.ite))
  else if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| exact OkAll.pure (by first | assumption | split <;> assumption)))
  else
    throwError "unexpected walk parameter computation {m.getAppFn}"

local macro "pnch_tac" hT:ident : tactic => `(tactic| (
  repeat pnch_prefix_step
  refine OkV.bind (OkR.ofEvalTo (guard_false _ _ $hT)) (fun _ h => ?_)
  subst h
  refine OkV.bind (Q := fun w => w.pnch = 0#1)
    (OkR.ite (fun h => absurd h (by decide)) (fun _ => OkR.pure rfl)) (fun _ h => OkV.ofAll ?_)
  repeat pnch_keep_step))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem el20_pnch (vr : VARange) (s0 : State) (hT : EvalTo (HaveTHExt ()) s0 false) :
    OkV (AArch64_S1TTWParamsEL20 .SS_NonSecure vr) s0 (fun w => w.pnch = 0#1) := by
  unfold AArch64_S1TTWParamsEL20
  pnch_tac hT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem el10_pnch (vr : VARange) (s0 : State) (hT : EvalTo (HaveTHExt ()) s0 false) :
    OkV (AArch64_S1TTWParamsEL10 vr) s0 (fun w => w.pnch = 0#1) := by
  unfold AArch64_S1TTWParamsEL10
  pnch_tac hT

/-- Without FEAT_THE, the walk parameters of both supported regimes have `pnch = 0`, for every
address and whatever `TCR2_ELx` holds. This is the `pnch` conjunct that `cfgAt` checks. -/
theorem walkPnch_zero {s : State} {r : Regime} {va : BitVec 64} {w : S1TTWParams}
    (hr : isV1Regime r = true) (the : featureAt s.regs .FEAT_THE = false)
    (h : runVal (AArch64_GetS1TTWParams r .SS_NonSecure va) s = some w) : w.pnch = 0#1 := by
  have hT : EvalTo (HaveTHExt ()) s false := the ▸ the_eval s
  refine OkV.runVal (P := fun w => w.pnch = 0#1) ?_ h
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at hr
  · unfold AArch64_GetS1TTWParams
    pnch_prefix_step
    exact el20_pnch _ s hT
  · unfold AArch64_GetS1TTWParams
    pnch_prefix_step
    exact el10_pnch _ s hT

end IsaWitness.Std.ArchFacts
