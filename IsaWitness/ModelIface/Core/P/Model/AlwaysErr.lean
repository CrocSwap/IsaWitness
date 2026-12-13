/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.AlwaysErr.Defs
import IsaWitness.ModelIface.Core.P.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.P.Model.Run

@[expose] public noncomputable section

/-!
# Model functions that never return normally

`AlwaysErr m`: every run of `m` ends in an error. `ae_auto [lemmas]` proves it structurally (binds,
`if`, `let`/`have`,
`do` join points, `match`), closing leaves with the given lemmas; it builds the proof term directly,
with no
unification search, so it scales to long model bodies. Exception entry (`AArch64_TakeException` and
its debug-state
variant, and the branch-target exception) never returns normally: after entry the model throws
`Error_ExceptionTaken`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std

theorem ae_bind {α β : Type} (m : SailM α) (k : α → SailM β) (h : ∀ a, AlwaysErr (k a)) : AlwaysErr
    (m >>= k) := by
  constructor
  intro s
  show ∃ e s', EStateM.bind m k s = _
  simp only [EStateM.bind]
  split
  · exact (h _).err _
  · exact ⟨_, _, rfl⟩

theorem ae_ite {α : Type} (c : Prop) [Decidable c] (a b : SailM α) (ha : AlwaysErr a) (hb :
    AlwaysErr b) :
    AlwaysErr (if c then a else b) := by
  split <;> assumption

theorem ae_let {α β : Type} (v : β) (f : β → SailM α) (h : AlwaysErr (f v)) : AlwaysErr
    (let x := v; f x) := h
theorem ae_have {α β : Type} (v : β) (f : β → SailM α) (h : AlwaysErr (f v)) : AlwaysErr
    (have x := v; f x) := h

/-- A `do` join point: prove the continuation once, then use it as a hypothesis (no inlining). -/
theorem ae_jp {α β : Type} (J : β → SailM α) (body : (β → SailM α) → SailM α) (hJ : ∀ a, AlwaysErr
    (J a))
    (hb : ∀ j : β → SailM α, (∀ a, AlwaysErr (j a)) → AlwaysErr (body j)) : AlwaysErr
        (have j := J; body j) :=
  hb J hJ

theorem ae_eoi : AlwaysErr (EndOfInstruction ()) := ⟨fun _ => ⟨_, _, rfl⟩⟩

open Lean Meta in
/-- Structural solver for `AlwaysErr m`: follows binds, `if`s, `let`/`have`, `do` join points, and
closes leaves
with known lemmas (`leaves`: model constant ↦ lemma taking the constant's arguments). Builds the
proof term
directly; no unification search. -/
meta partial def aeSolve (leaves : List (Name × Name)) (g : MVarId) (facts : List (Expr × Expr)) :
    MetaM Unit := do
  let t ← instantiateMVars (← g.getType)
  let t ← whnfR t
  unless t.isAppOfArity ``AlwaysErr 2 do throwError "aeSolve: goal is not AlwaysErr: {t}"
  let α := t.getArg! 0
  let m := (t.getArg! 1).headBeta
  -- zeta: `let`/`have` (non-join-point)
  if let .letE n ty v b _ := m then
    if n.toString.startsWith "__do_jp" then
      if let .forallE _ β _ _ := ty then
        let body := Expr.lam n ty b .default
        let gJ ← mkFreshExprSyntheticOpaqueMVar
          (← withLocalDeclD `a β fun a =>
              do mkForallFVars #[a] (mkApp2 (.const ``AlwaysErr []) α (mkApp v a)))
        let gB ← mkFreshExprSyntheticOpaqueMVar
          (← withLocalDeclD n ty fun j => do
            let hjT ← withLocalDeclD `a β fun a =>
                do mkForallFVars #[a] (mkApp2 (.const ``AlwaysErr []) α (mkApp j a))
            withLocalDeclD `hj hjT fun hj => do
              mkForallFVars #[j, hj] (mkApp2 (.const ``AlwaysErr []) α (b.instantiate1 j)))
        g.assign (mkAppN (.const ``ae_jp []) #[α, β, v, body, gJ, gB])
        let (a, gJ') ← gJ.mvarId!.intro1
        aeSolve leaves gJ' facts
        let _ := a
        let (fv, gB') ← gB.mvarId!.introN 2
        aeSolve leaves gB' ((Expr.fvar fv[0]!, Expr.fvar fv[1]!) :: facts)
        return
    let g' ← g.replaceTargetDefEq (mkApp2 (.const ``AlwaysErr []) α (b.instantiate1 v))
    return ← aeSolve leaves g' facts
  if m.isAppOfArity ``letFun 4 then
    let v := m.getArg! 2; let f := m.getArg! 3
    let g' ← g.replaceTargetDefEq (mkApp2 (.const ``AlwaysErr []) α (mkApp f v).headBeta)
    return ← aeSolve leaves g' facts
  if m.isAppOfArity ``Bind.bind 6 then
    let β := m.getArg! 2; let x := m.getArg! 4; let k := m.getArg! 5
    let h ← mkFreshExprSyntheticOpaqueMVar
      (← withLocalDeclD `a β fun a =>
          do mkForallFVars #[a] (mkApp2 (.const ``AlwaysErr []) α (mkApp k a)))
    g.assign (mkAppN (.const ``ae_bind []) #[β, α, x, k, h])
    let (_, g') ← h.mvarId!.intro1
    return ← aeSolve leaves g' facts
  if m.isAppOfArity ``ite 5 then
    let c := m.getArg! 1; let inst := m.getArg! 2; let a := m.getArg! 3; let b := m.getArg! 4
    let ha ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (.const ``AlwaysErr []) α a)
    let hb ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (.const ``AlwaysErr []) α b)
    g.assign (mkAppN (.const ``ae_ite []) #[α, c, inst, a, b, ha, hb])
    aeSolve leaves ha.mvarId! facts
    return ← aeSolve leaves hb.mvarId! facts
  if let .fvar fv := m.getAppFn then
    for (j, hj) in facts do
      if j == .fvar fv then
        g.assign (mkAppN hj m.getAppArgs)
        return
  if let .const c _ := m.getAppFn then
    for (k, lem) in leaves do
      if k == c then
        let l ← mkConstWithFreshMVarLevels lem
        let n := (← inferType l).getForallArity
        g.assign (mkAppN l (m.getAppArgs.extract 0 n))
        return
    if (← Meta.isMatcher c) then
      let g ← g.replaceTargetDefEq (mkApp2 (.const ``AlwaysErr []) α m)
      let gs ← Lean.Meta.Split.splitMatch g m
      for g' in gs do
        aeSolve leaves g' facts
      return
  throwError "aeSolve: unsupported program head {m.getAppFn}"

open Lean Elab Tactic in
elab "ae_auto" "[" ls:ident,* "]" : tactic => do
  let leaves ← ls.getElems.toList.mapM fun l => do
    let lem ← realizeGlobalConstNoOverloadWithInfo l
    let some ci := (← getEnv).find? lem | throwError "unknown {lem}"
    -- the leaf constant is the head of the lemma's AlwaysErr argument
    let ty ← Meta.forallTelescope ci.type fun _ b => pure b
    let some c := (ty.getArg! 1).getAppFn.constName? | throwError "bad leaf lemma {lem}"
    pure (c, lem)
  let g ← getMainGoal
  aeSolve leaves g []
  replaceMainGoal []

theorem ae_debug (t : BitVec 2) (e : ExceptionRecord) : AlwaysErr (AArch64_TakeExceptionInDebugState
    t e) := by
  delta AArch64_TakeExceptionInDebugState
  ae_auto [ae_eoi]

theorem ae_take (t : BitVec 2) (e : ExceptionRecord) (r : BitVec 64) (o : Int) :
    AlwaysErr (AArch64_TakeException t e r o) := by
  delta AArch64_TakeException
  ae_auto [ae_eoi, ae_debug]

theorem ae_bte (va : BitVec 52) : AlwaysErr (AArch64_BranchTargetException va) := by
  delta AArch64_BranchTargetException
  ae_auto [ae_eoi, ae_take]


end IsaWitness.Std
