/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.Det
public import IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.Std.Arch.Translate.Internal.Facts

/-!
# One-run register-only postconditions, tracking `e0pd` (plan item 3.6)

`AArch64_S1TTWParamsEL10` / `…EL20` set `e0pd` from `TCR_ELx.E0PD0` / `E0PD1` (by VA half) when FEAT_E0PD is
implemented, else 0. The run machinery is `ArchFactsProof.C3Shared`'s, tracking `e0pd` through the walk-parameter
blocks instead of `ee`/`ha`/`hd`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

@[expose] public section

namespace IsaWitness.Std.Cycle.Proof.S3StraddleOkR
set_option autoImplicit false

def OkR {α : Type} (m : SailM α) (s0 : State) (P : α → Prop) : Prop :=
  ∀ t v u, t.regs = s0.regs → m t = .ok v u → u.regs = s0.regs ∧ P v

theorem OkR.pure {α : Type} {v : α} {s0 : State} {P : α → Prop} (h : P v) : OkR (Pure.pure v : SailM α) s0 P := by
  intro t w u ht hr; cases hr; exact ⟨ht, h⟩

theorem OkR.bind {α β : Type} {x : SailM α} {f : α → SailM β} {s0 : State} {Q : α → Prop} {P : β → Prop}
    (hx : OkR x s0 Q) (hf : ∀ a, Q a → OkR (f a) s0 P) : OkR (x >>= f) s0 P := by
  intro t v u ht hr
  simp only [Bind.bind, EStateM.bind] at hr
  split at hr
  · rename_i a s1 h1
    obtain ⟨hs1, hq⟩ := hx _ _ _ ht h1
    exact hf a hq _ _ _ hs1 hr
  · cases hr

theorem OkR.ite {α : Type} {c : Prop} [Decidable c] {x y : SailM α} {s0 : State} {P : α → Prop}
    (hx : c → OkR x s0 P) (hy : ¬c → OkR y s0 P) : OkR (if c then x else y) s0 P := by
  by_cases h : c
  · simp only [h, ite_true]; exact hx h
  · simp only [h, ite_false]; exact hy h

theorem OkR.bindAssoc {α β γ : Type} {x : SailM α} {g : α → SailM β} {f : β → SailM γ} {s0 : State}
    {P : γ → Prop} (h : OkR (x >>= fun a => g a >>= f) s0 P) : OkR ((x >>= g) >>= f) s0 P := by
  simpa only [bind_assoc] using h

theorem OkR.pureBind {α β : Type} {v : α} {f : α → SailM β} {s0 : State} {P : β → Prop}
    (h : OkR (f v) s0 P) : OkR (Pure.pure v >>= f) s0 P := h

theorem OkR.readReg {α : Type} (r : RegisterRef Regs α) {s0 : State} :
    OkR (PreSail.readReg r : SailM α) s0 (· = r.get s0.regs) := by
  intro t v u ht hr
  obtain ⟨u', h1, g⟩ := EvalTo.readReg r (s0 := s0) t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

theorem OkR.ofEvalTo {α : Type} {x : SailM α} {s0 : State} {v : α} (h : EvalTo x s0 v) : OkR x s0 (· = v) := by
  intro t w u ht hr
  obtain ⟨u', h1, g⟩ := h t ht
  rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, rfl⟩

theorem OkR.ofDetH {α : Type} {x : SailM α} {s0 : State} {R : α → α → Prop} (h : DetH x x s0 R) :
    OkR x s0 (fun _ => True) := by
  intro t v u ht hr
  rcases h t t ht ht with ⟨v1, u1, -, -, h1, -, g, -⟩ | ⟨e, u1, -, -, h1, -⟩
  · rw [h1] at hr; cases hr; exact ⟨g.1.trans ht, trivial⟩
  · rw [h1] at hr; cases hr

theorem OkR.mono {α : Type} {x : SailM α} {s0 : State} {P Q : α → Prop} (h : OkR x s0 P) (hPQ : ∀ a, P a → Q a) :
    OkR x s0 Q := fun t v u ht hr => let r := h t v u ht hr; ⟨r.1, hPQ _ r.2⟩

theorem OkR.runVal {α : Type} {m : SailM α} {s0 s : State} {P : α → Prop} (h : OkR m s0 P) {v : α}
    (hv : runVal m s = some v) (hs : s.regs = s0.regs) : P v := by
  unfold IsaWitness.Std.Translate.runVal at hv
  split at hv
  · rename_i w u hr; cases hv; exact (h _ _ _ hs hr).2
  · cases hv

set_option maxRecDepth 100000 in
/-- Run-OK facts the stage 1 parameter programs reach several times, proved once (`det_tac` per call site
re-derived each, 12 s for the granule query alone). -/
theorem haveS1TG_ok (tgx : TGx) (s0 : State) : OkR (AArch64_HaveS1TG tgx) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
theorem el2Enabled_ok (s0 : State) : OkR (EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
theorem sctlr2El2_ok (s0 : State) : OkR (IsSCTLR2EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
theorem tcr2El1_ok (s0 : State) : OkR (IsTCR2EL1Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
theorem tcr2El2_ok (s0 : State) : OkR (IsTCR2EL2Enabled ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

set_option maxRecDepth 100000 in
theorem undefS1TTW_ok (l : ChoiceLabel) (s0 : State) :
    OkR (undefined_S1TTWParams l ()) s0 (fun _ => True) :=
  OkR.ofDetH (R := fun _ _ => True) (by det_tac)

theorem iteFalse_ok {c : Prop} [Decidable c] {x : SailM Bool} {s0 : State}
    (h : OkR x s0 (fun _ => True)) : OkR (if c then x else pure false) s0 (fun _ => True) :=
  OkR.ite (fun _ => h) (fun _ => OkR.pure trivial)

/-- Walk parameters whose `e0pd` equals that of `w`. -/
abbrev SameE0pd (w a : S1TTWParams) : Prop := a.e0pd = w.e0pd

/-- Head-normalize the program of an `OkR` goal. -/
elab "okr0_norm" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let ty ← Lean.instantiateMVars (← g.getType)
    let args := ty.getAppArgs
    let x ← Lean.Meta.whnfCore args[1]!.consumeMData
    if x == args[1]! then throwError "okr0_norm: no progress at {x.getAppFn}"
    Lean.Elab.Tactic.replaceMainGoal [← g.replaceTargetDefEq (Lean.mkAppN ty.getAppFn (args.set! 1 x))]

/-- The latest local of walk-parameter type. -/
meta def lastWalkParams0 : Lean.MetaM (Option Lean.Expr) := do
  let mut r := none
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail then continue
    if (← Lean.instantiateMVars d.type).isConstOf ``S1TTWParams then r := some d.toExpr
  return r

/-- The walk parameters a branch block starts from: the value of its first `pure` branch reached through `else`
branches (the code generator's `if c then do … else pure walkparams`). -/
meta partial def blockBase0? (x : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let x ← Lean.Meta.whnfCore x.consumeMData
  if x.isAppOfArity ``ite 5 then
    match ← blockBase0? x.getAppArgs[4]! with
    | some b => return some b
    | none => blockBase0? x.getAppArgs[3]!
  else if x.isAppOfArity ``Pure.pure 4 then
    let v := x.getAppArgs[3]!
    if v.hasLooseBVars then return none
    return some v
  else return none

meta def okr0StepCore : Lean.Elab.Tactic.TacticM Unit := do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
  let ty ← Lean.instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``OkR 4 do throwError "okr0_step: not OkR"
  let m := ty.getAppArgs[1]!.consumeMData
  let run (t : Lean.TSyntax `tactic) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.evalTactic t
  if m.isLet || m.isMData || m.isHeadBetaTarget then run (← `(tactic| okr0_norm)); return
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
      -- the VA-range block sets `e0pd`: its postcondition is `e0pd = E` (`E` generalized from the goal)
      if xty.isConstOf ``S1TTWParams && x.isAppOf ``ite &&
          ((x.getAppArgs[1]!).find? (fun e => e.isConstOf ``VARange.VARange_LOWER)).isSome then
        let eI := Lean.mkIdent `E
        run (← `(tactic| refine OkR.bind (Q := fun a => a.e0pd = $eI) ?_ (fun _ _ => ?_)))
        return
      -- a walk-parameter block: it keeps the controls of the latest walk parameters
      if xty.isConstOf ``S1TTWParams && (x.isAppOf ``ite || x.isAppOf ``Bind.bind) then
        let base? ← match ← blockBase0? x with
          | some b => pure (some b)
          | none => lastWalkParams0
        if let some w := base? then
          let wS ← Lean.Elab.Term.exprToSyntax w
          run (← `(tactic| refine OkR.bind (Q := SameE0pd $wS) ?_ (fun _ _ => ?_)))
          return
      -- a value from an `EvalTo` hypothesis, or by evaluating a register-only block
      let saved ← Lean.Elab.Tactic.saveState
      try
        run (← `(tactic| (refine OkR.bind (OkR.ofEvalTo (by first | assumption | eval_tac)) (fun _ h => ?_); subst h)))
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
        run (← `(tactic| refine OkR.bind (OkR.ofDetH (R := fun _ _ => True) (by det_tac)) (fun _ _ => ?_)))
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
    try run (← `(tactic| okr0_norm))
    catch _ => throwError "okr0_step: unexpected program head {m.getAppFn}"

elab "okr0_step" : tactic => okr0StepCore

/-- Close a `SameE0pd` leaf: the controls are unchanged in every branch of the record. -/
macro "okr0_leaf" : tactic => `(tactic| first
  | (exfalso; exact absurd ‹(VARange.VARange_UPPER == VARange.VARange_LOWER) = true› (by decide))
  | (
  repeat' (first | rfl | ((try simp only [SameE0pd] at *); simp only [*]; done) | split)))

/-- Step to the leaves, closing each `SameE0pd` leaf: an iterative worklist (a `repeat` nests as deep as the bind
chain). Goals no rule closes are left. -/
meta def okr0TacCore : Lean.Elab.Tactic.TacticM Unit := do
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
            Lean.Elab.Tactic.evalTactic (← `(tactic| okr0_leaf)))
          pure gs.isEmpty
        catch _ => pure false
      if leaf then todo := rest
      else
        saved.restore (restoreInfo := false)
        let step ← try
            pure (some (← Lean.Elab.Tactic.run g (Lean.Elab.Tactic.withoutRecover okr0StepCore)))
          catch _ => pure none
        match step with
        | some gs => todo := gs ++ rest
        | none => left := left ++ [g]; todo := rest
  Lean.Elab.Tactic.setGoals (left ++ todo)

elab "okr0_tac" : tactic => okr0TacCore



end IsaWitness.Std.Cycle.Proof.S3StraddleOkR
