/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-!
## OkR: one-run postconditions of register-only model code, from fixed registers

`OkR m s0 P`: every successful run of `m` from a state with `s0`'s registers keeps the registers and
returns a value
satisfying `P`. Unlike the two-run `DetH`, values read along the run stay available to the
postcondition. `okr_tac`
steps binds, branches and register reads; opaque model calls are framed by `det_tac` or valued by an
`EvalTo`
hypothesis; branch blocks of walk-parameter type carry an invariant (the controls `ee`, `ha`, `hd`
unchanged).
-/

omit hMF in
private def OkR {α : Type} (m : SailM α) (s0 : State) (P : α → Prop) : Prop :=
  ∀ t v u, t.regs = s0.regs → m t = .ok v u → u.regs = s0.regs ∧ P v

private theorem OkR.pure {α : Type} {v : α} {s0 : State} {P : α → Prop} (h : P v) : OkR (Pure.pure v
    : SailM α) s0 P := by
  intro t w u ht hr; cases hr; exact ⟨ht, h⟩

private theorem OkR.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : α → Prop} {P
    : β → Prop}
    (hx : OkR x s0 Q) (hf : ∀ a, Q a → OkR (f a) s0 P) : OkR (x >>= f) s0 P := by
  intro t v u ht hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    obtain ⟨hs1, hq⟩ := hx _ _ _ ht h1
    exact hf a hq _ _ _ hs1 hr
  · cases hr

private theorem OkR.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s0 : State} {P : α →
    Prop}
    (hx : c → OkR x s0 P) (hy : ¬c → OkR y s0 P) : OkR (if c then x else y) s0 P := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

private theorem OkR.bindAssoc {α β γ : Type} {x : SailM α} {g : α → SailM β} {f : β → SailM γ} {s0 :
    State}
    {P : γ → Prop} (h : OkR (x >>= fun a => g a >>= f) s0 P) : OkR ((x >>= g) >>= f) s0 P := by
  simpa only [bind_assoc] using h

private theorem OkR.pureBind {α β : Type} {v : α} {f : α → SailM β} {s0 : State} {P : β → Prop}
    (h : OkR (f v) s0 P) : OkR (Pure.pure v >>= f) s0 P := h

private theorem OkR.readReg {α : Type} (r : RegisterRef Regs α) {s0 : State} :
    OkR (PreSail.readReg r : SailM α) s0 (· = r.get s0.regs) := by
  intro t v u ht hr
  obtain ⟨u', h1, g⟩ := EvalTo.readReg r (s0 := s0) t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

private theorem OkR.ofEvalTo {α : Type} {x : SailM α} {s0 : State} {v : α} (h : EvalTo x s0 v) : OkR
    x s0 (· = v) := by
  intro t w u ht hr
  obtain ⟨u', h1, g⟩ := h t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

private theorem OkR.ofDetH {α : Type} {x : SailM α} {s0 : State} {R : α → α → Prop} (h : DetH x x s0
    R) :
    OkR x s0 (fun _ => True) := by
  intro t v u ht hr
  rcases h t t ht ht with ⟨v1, u1, -, -, h1, -, g, -⟩ | ⟨e, u1, -, -, h1, -⟩
  · rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, trivial⟩
  · rw [h1] at hr; cases hr

private theorem OkR.mono {α : Type} {x : SailM α} {s0 : State} {P Q : α → Prop} (h : OkR x s0 P)
    (hPQ : ∀ a, P a → Q a) :
    OkR x s0 Q := fun t v u ht hr => let r := h t v u ht hr; ⟨r.1, hPQ _ r.2⟩

private theorem OkR.runVal {α : Type} {m : SailM α} {s0 s : State} {P : α → Prop} (h : OkR m s0 P)
    {v : α}
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · rename_i w u hr; cases hv; exact (h _ _ _ hs hr).2
  · cases hv

set_option maxRecDepth 100000 in
/-- Run-OK facts the stage 1 parameter programs reach several times, proved once (`det_tac` per call
site
re-derived each, 12 s for the granule query alone). -/
private theorem haveS1TG_ok (tgx : TGx) (s0 : State) : OkR (AArch64_HaveS1TG tgx) s0 (fun _ => True)
    :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
private theorem el2Enabled_ok (s0 : State) : OkR (EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
private theorem sctlr2El2_ok (s0 : State) : OkR (IsSCTLR2EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
private theorem tcr2El1_ok (s0 : State) : OkR (IsTCR2EL1Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
private theorem tcr2El2_ok (s0 : State) : OkR (IsTCR2EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
private theorem undefS1TTW_ok (l : ChoiceLabel) (s0 : State) :
    OkR (undefined_S1TTWParams l ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

private theorem iteFalse_ok {c : Prop} [Decidable c] {x : SailM Bool} {s0 : State}
    (h : OkR x s0 (fun _ => True)) : OkR (if c then x else pure false) s0 (fun _ => True) :=
  OkR.ite (fun _ => h) (fun _ => OkR.pure trivial)

omit hMF in
/-- Walk parameters whose stage 1 controls (`ee`, `ha`, `hd`) equal those of `w`. -/
private abbrev SameCtl (w a : S1TTWParams) : Prop := a.ee = w.ee ∧ a.ha = w.ha ∧ a.hd = w.hd

/-- Head-normalize the program of an `OkR` goal. -/
elab "okr_norm" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let x ← Lean.Meta.whnfCore args[1]!.consumeMData
    if x == args[1]! then throwError "okr_norm: no progress at {x.getAppFn}"
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq (Lean.mkAppN ty.getAppFn (args.set! 1
        x))]

/-- The latest local of walk-parameter type. -/
meta def lastWalkParams : Lean.MetaM (Option Lean.Expr) := do
  let mut r := none
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    if (← Lean.instantiateMVars d.type).isConstOf ``S1TTWParams then r := some d.toExpr
  return r

/-- The walk parameters a branch block starts from: the value of its first `pure` branch reached
through `else`
branches (the code generator's `if c then do … else pure walkparams`). -/
meta partial def blockBase? (x : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let x ← Lean.Meta.whnfCore x.consumeMData
  if x.isAppOfArity ``ite 5 then
    match ← blockBase? x.getAppArgs[4]! with
    | some b => return some b
    | none => blockBase? x.getAppArgs[3]!
  else if x.isAppOfArity ``Pure.pure 4 then
    let v := x.getAppArgs[3]!
    if v.hasLooseBVars then return none
    return some v
  else return none

meta def okrStepCore : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkR 4 do throwError "okr_step: not OkR"
  let m := ty.getAppArgs[1]!.consumeMData
  let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic
      t
  if m.isLet || m.isMData || m.isHeadBetaTarget then run (← `(tactic| okr_norm)); return
  match m.getAppFn.constName? with
  | some ``Pure.pure => run (← `(tactic| refine OkR.pure ?_))
  | some ``ite => run (← `(tactic| refine OkR.ite (fun _ => ?_) (fun _ => ?_)))
  | some ``Bind.bind =>
    let x ← Lean.Meta.whnfCore (m.getAppArgs[4]!.consumeMData)
    let xty := m.getAppArgs[2]!
    match x.getAppFn.constName? with
    | some ``Bind.bind => run (← `(tactic| refine OkR.bindAssoc ?_))
    | some ``Pure.pure => run (← `(tactic| refine OkR.pureBind ?_))
    | _ =>
      if headLast x == "readReg" then
        run (← `(tactic| (refine OkR.bind (OkR.readReg _) (fun _ h => ?_); subst h)))
        return
      -- a walk-parameter block: it keeps the controls of the latest walk parameters
      if xty.isConstOf ``S1TTWParams && (x.isAppOf ``ite || x.isAppOf ``Bind.bind) then
        let base? ← match ← blockBase? x with
          | some b => pure (some b)
          | none => lastWalkParams
        if let some w := base? then
          let wS ← Lean.Elab.Term.exprToSyntax w
          run (← `(tactic| refine OkR.bind (Q := SameCtl $wS) ?_ (fun _ _ => ?_)))
          return
      -- a value from an `EvalTo` hypothesis, or by evaluating a register-only block
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| (refine OkR.bind (OkR.ofEvalTo (by first | assumption | eval_tac)) (fun _
                            h => ?_); subst h)))
        return
      catch _ => saved.restore (restoreInfo := false)
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| first
          | refine OkR.bind (haveS1TG_ok _ _) (fun _ _ => ?_)
          | refine OkR.bind (el2Enabled_ok _) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (sctlr2El2_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (tcr2El1_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (iteFalse_ok (tcr2El2_ok _)) (fun _ _ => ?_)
          | refine OkR.bind (undefS1TTW_ok _ _) (fun _ _ => ?_)))
        return
      catch _ => saved.restore (restoreInfo := false)
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| refine OkR.bind (OkR.ofDetH (R := fun _ _ => True) (by det_tac)) (fun _
            _ => ?_)))
        return
      catch e =>
        saved.restore (restoreInfo := false)
        -- inline a model call `det_tac` cannot frame whole
        match x.getAppFn.constName? with
        | some n =>
          if isModelFn x then run (← `(tactic| unfold $(Lean.mkIdent n):ident))
          else throw e
        | none => throw e
  | _ =>
    try run (← `(tactic| okr_norm))
    catch _ => throwError "okr_step: unexpected program head {m.getAppFn}"

elab "okr_step" : tactic => okrStepCore

/-- Close a `SameCtl` leaf: the controls are unchanged in every branch of the record. -/
local macro "okr_leaf" : tactic => `(tactic| (refine ⟨?_, ?_, ?_⟩ <;>
  repeat' (first | rfl | ((try simp only [SameCtl] at *); simp only [*]; done) | split)))

/-- Step to the leaves, closing each `SameCtl` leaf: an iterative worklist (a `repeat` nests as deep
as the bind
chain). Goals no rule closes are left. -/
meta def okrTacCore : Lean.Elab.Tactic.TacticM Unit := do
  let mut todo ← Lean.Elab.Tactic.getGoals
  let mut left : List Lean.MVarId := []
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then todo := rest; continue
      let saved ← Lean.Elab.Tactic.saveState
      let leaf ← try
          let gs ← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover <|
            Lean.Elab.Tactic.evalTactic (← `(tactic| okr_leaf)))
          pure gs.isEmpty
        catch _ => pure false
      if leaf then todo := rest
      else
        saved.restore (restoreInfo := false)
        let step ← try
            pure (some (← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover okrStepCore)))
          catch _ => pure none
        match step with
        | some gs => todo := gs ++ rest
        | none => left := left ++ [g]; todo := rest
  Lean.Elab.Tactic.setGoals (left ++ todo)

elab "okr_tac" : tactic => okrTacCore


private theorem hafdbs_eval (s0 : State) :
    EvalTo (HaveAccessFlagUpdateExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature
          Feature.FEAT_HAFDBS)]!) := by
  unfold HaveAccessFlagUpdateExt IsFeatureImplemented; eval_tac
private theorem dbm_eval (s0 : State) :
    EvalTo (HaveDirtyBitModifierExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature
          Feature.FEAT_HAFDBS)]!) := by
  unfold HaveDirtyBitModifierExt IsFeatureImplemented; eval_tac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem el10_ctl (vr : VARange) (s0 : State) (b : Bool) (hA : EvalTo
    (HaveAccessFlagUpdateExt ()) s0 b)
    (hD : EvalTo (HaveDirtyBitModifierExt ()) s0 b) :
    OkR (AArch64_S1TTWParamsEL10 vr) s0 (fun a =>
        a.ee = _get_SCTLR_EL1_Type_EE (Register.SCTLR_EL1.get s0.regs) ∧
      a.ha = (if b then _get_TCR_EL1_Type_HA (Register.TCR_EL1.get s0.regs) else 0#1) ∧
      a.hd = (if b then _get_TCR_EL1_Type_HD (Register.TCR_EL1.get s0.regs) else 0#1)) := by
  unfold AArch64_S1TTWParamsEL10
  okr_tac

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem el20_ctl (vr : VARange) (s0 : State) (b : Bool) (hA : EvalTo
    (HaveAccessFlagUpdateExt ()) s0 b)
    (hD : EvalTo (HaveDirtyBitModifierExt ()) s0 b) :
    OkR (AArch64_S1TTWParamsEL20 .SS_NonSecure vr) s0 (fun a =>
      a.ee = _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s0.regs) ∧
      a.ha = (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 21 else 39)) 1 else
            0#1) ∧
      a.hd = (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 22 else 40)) 1 else
            0#1)) := by
  unfold AArch64_S1TTWParamsEL20
  okr_tac

omit hMF in
/-- The stage 1 controls (`ee`, `ha`, `hd`) of a V1 regime, given FEAT_HAFDBS (`b`). -/
private def ctlOf (r : Regime) (s0 : State) (b : Bool) : BitVec 1 × BitVec 1 × BitVec 1 :=
  match r with
  | .Regime_EL10 =>
    (_get_SCTLR_EL1_Type_EE (Register.SCTLR_EL1.get s0.regs),
      (if b then _get_TCR_EL1_Type_HA (Register.TCR_EL1.get s0.regs) else 0#1),
      (if b then _get_TCR_EL1_Type_HD (Register.TCR_EL1.get s0.regs) else 0#1))
  | _ =>
    (_get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s0.regs),
      (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 21 else 39)) 1 else
            0#1),
      (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 22 else 40)) 1 else
            0#1))

set_option maxRecDepth 100000 in
private theorem getS1TTWParams_ctl (r : Regime) (hr : isV1Regime r = true) (va : BitVec 64) (s0 :
    State) (b : Bool)
    (hA : EvalTo (HaveAccessFlagUpdateExt ()) s0 b) (hD : EvalTo (HaveDirtyBitModifierExt ()) s0 b)
        :
    OkR (AArch64_GetS1TTWParams r .SS_NonSecure va) s0 (fun a => (a.ee, a.ha, a.hd) = ctlOf r s0 b)
        := by
  cases r <;> simp only [isV1Regime, Bool.false_eq_true] at hr
  · unfold AArch64_GetS1TTWParams
    iterate 4 okr_step
    exact (el20_ctl _ s0 b hA hD).mono fun a h => by simp only [ctlOf, h.1, h.2.1, h.2.2]
  · unfold AArch64_GetS1TTWParams
    iterate 4 okr_step
    exact (el10_ctl _ s0 b hA hD).mono fun a h => by simp only [ctlOf, h.1, h.2.1, h.2.2]

/-- The two VA halves of one state share the walk controls an update depends on. -/
theorem cfgAtSharedWalkControls : CfgAtSharedWalkControls := by
  intro s va va' c c' h h'
  obtain ⟨wp, f⟩ := cfgAt_facts h
  obtain ⟨wp', f'⟩ := cfgAt_facts h'
  have hreg : c.regime = c'.regime := Option.some.inj (f.regime.symm.trans f'.regime)
  have k := (getS1TTWParams_ctl c.regime f.v1 va s _ (hafdbs_eval s) (dbm_eval s)).runVal f.wpRun
      rfl
  have k' := (getS1TTWParams_ctl c'.regime f'.v1 va' s _ (hafdbs_eval s) (dbm_eval s)).runVal
      f'.wpRun rfl
  rw [← hreg, ← k] at k'
  simp only [Prod.mk.injEq] at k'
  obtain ⟨hee, hha, hhd⟩ := k'
  exact ⟨hreg, by rw [f.ee, f'.ee, hee], by rw [f.ha, f'.ha, hha], by rw [f.hd, f'.hd, hhd]⟩

end IsaWitness.Std.ArchFacts
