/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintOk.DebugOkBase
public meta import Lean

/-!
# `CallFootprintOk.OkInvTactic`: lightweight tactic for `OkInv (DebugEq b₀ w₀ c₀)`

Recursively discharges `OkInv (DebugEq b₀ w₀ c₀) m` over Sail monadic terms (`bind`, `pure`,
`throw`, `map`, `ite`, `dite`, `match`, `SailME.run`, `IntRange.forIn'`, `readReg`, `writeReg`
outside the 3 debug-count registers, `occLabel`, `assert`, `undefined_*`), using user-supplied
`OkInv` / `SuccessFrame.Preserves` facts and unfolding small local Sail helpers as needed.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.SuccessFrame

namespace IsaWitness.Std.Mem.CallFootprintOk
set_option autoImplicit false

namespace OkInv

theorem get_inv {ε σ : Type} (P : σ → Prop) : OkInv P (EStateM.get : EStateM ε σ σ) :=
  fun _ _ _ hs h => by cases h; exact hs

theorem except_pure_inv {ε ε' σ α : Type} (P : σ → Prop) (a : α) :
    OkInv P (ExceptT.pure a : ExceptT ε' (EStateM ε σ) α) :=
  pure_inv P (Except.ok a)

theorem except_throw_inv {ε ε' σ α : Type} (P : σ → Prop) (e : ε') :
    OkInv P (ExceptT.mk (EStateM.pure (Except.error e)) : ExceptT ε' (EStateM ε σ) α) :=
  pure_inv P (Except.error e)

theorem sailME_throw_inv {ρ α : Type} (P : State → Prop) (e : ρ) :
    OkInv P (SailME.throw e : SailME ρ α) :=
  pure_inv P (Except.error (Sum.inr e))

theorem sailThrow_inv {α : Type} (P : State → Prop) (e : ArmFull.exception) :
    OkInv P (sailThrow e : SailM α) :=
  fun _ _ _ _ h => by cases h

theorem occLabel_dbg3_inv {b₀ w₀ c₀ : Int} (k : Nat) :
    OkInv (DebugEq b₀ w₀ c₀) (occLabel k : SailM ChoiceLabel) := by
  intro s v t hs h
  change EStateM.Result.ok _ { s with choiceOcc := _ } = EStateM.Result.ok v t at h
  cases h; exact hs

theorem undef_bv_inv {P : State → Prop} (l : ChoiceLabel) (n : Nat) :
    OkInv P (undefined_bitvector_at l n : SailM (BitVec n)) := by
  intro s v t hs h
  unfold undefined_bitvector_at PreSail.undefined_bitvector_at PreSail.chooseAt at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure] at h
  cases h; exact hs

theorem undef_bool_inv {P : State → Prop} (l : ChoiceLabel) :
    OkInv P (undefined_bool_at l () : SailM Bool) := by
  intro s v t hs h
  unfold undefined_bool_at PreSail.undefined_bool_at PreSail.chooseAt at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure] at h
  cases h; exact hs

theorem undef_int_inv {P : State → Prop} (l : ChoiceLabel) :
    OkInv P (undefined_int_at l () : SailM Int) := by
  intro s v t hs h
  unfold undefined_int_at PreSail.undefined_int_at PreSail.chooseAt at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure] at h
  cases h; exact hs

theorem undef_nat_inv {P : State → Prop} (l : ChoiceLabel) :
    OkInv P (undefined_nat_at l () : SailM Nat) := by
  intro s v t hs h
  unfold undefined_nat_at PreSail.undefined_nat_at PreSail.chooseAt at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure] at h
  cases h; exact hs

theorem undef_range_inv {P : State → Prop} (l : ChoiceLabel) (lo hi : Int) :
    OkInv P (undefined_range_at l lo hi : SailM Int) := by
  intro s v t hs h
  unfold undefined_range_at PreSail.undefined_range_at PreSail.chooseAt at h
  simp only [bind, get, getThe, MonadStateOf.get, pure] at h
  split at h
  · cases h; exact hs
  · cases h

theorem internal_pick_inv {α : Type} {P : State → Prop} (l : ChoiceLabel) (xs : List α) :
    OkInv P (internal_pick_at l xs : SailM α) := by
  intro s v t hs h
  unfold internal_pick_at PreSail.internal_pick_at PreSail.chooseAt at h
  simp only [bind, get, getThe, MonadStateOf.get, pure] at h
  cases xs with
  | nil => cases h
  | cons a as => cases h; exact hs

theorem writeReg_dbg3_inv {α : Type} {b₀ w₀ c₀ : Int} (r : RegisterRef Regs α) (v : α)
    (h : ∀ q : Regs, (r.set v q).bank_Int .NUM_BREAKPOINTS = q.bank_Int .NUM_BREAKPOINTS ∧
      (r.set v q).bank_Int .NUM_WATCHPOINTS = q.bank_Int .NUM_WATCHPOINTS ∧
      (r.set v q).bank_Int .«__num_ctx_breakpoints» = q.bank_Int .«__num_ctx_breakpoints») :
    OkInv (DebugEq b₀ w₀ c₀) (writeReg r v : SailM Unit) := by
  intro s _ t hs hw
  change EStateM.Result.ok () { s with regs := r.set v s.regs } = EStateM.Result.ok _ t at hw
  cases hw
  have ⟨h1, h2, h3⟩ := h s.regs
  show ( (r.set v s.regs).bank_Int .NUM_BREAKPOINTS,
         (r.set v s.regs).bank_Int .NUM_WATCHPOINTS,
         (r.set v s.regs).bank_Int .«__num_ctx_breakpoints» ) = (b₀, w₀, c₀)
  rw [h1, h2, h3]; exact hs

theorem int_range_forIn'_inv {ε σ β : Type} {P : σ → Prop} (range : IntRange) (init : β)
    (body : (index : Int) → index ∈ range → β → EStateM ε σ (ForInStep β))
    (hbody : ∀ index member value, OkInv P (body index member value)) :
    OkInv P (IntRange.forIn' range init body) :=
  int_range_loop_inv range body hbody init range.start (by simp)

theorem int_range_forIn'_except_inv {ε ε' σ β : Type} {P : σ → Prop} (range : IntRange) (init : β)
    (body : (index : Int) → index ∈ range → β → ExceptT ε' (EStateM ε σ) (ForInStep β))
    (hbody : ∀ index member value, OkInv P (body index member value)) :
    OkInv P (IntRange.forIn' (m := ExceptT ε' (EStateM ε σ)) range init body) :=
  int_range_loop_except_inv range body hbody init range.start (by simp)

end OkInv

meta section
open Lean Meta Elab Tactic

def tryApplyConst (g : MVarId) (nm : Name) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let c ← mkConstWithFreshMVarLevels nm
    let sub ← g.apply c
    return some sub
  catch _ =>
    restoreState s
    return none

def tryApplyExpr (g : MVarId) (e : Expr) : MetaM (Option (List MVarId)) := do
  let s ← saveState
  try
    let sub ← g.apply e
    return some sub
  catch _ =>
    restoreState s
    return none

def introForalls (g : MVarId) : MetaM MVarId := do
  let mut cur := g
  while true do
    let ty ← instantiateMVars (← cur.getType)
    if ty.isForall then
      let (_, next) ← cur.intro1
      cur := next
    else
      break
  return cur

def isMonadicType (t : Expr) : MetaM Bool := do
  let (_, _, body) ← forallMetaTelescope t
  let fn := body.getAppFn
  return fn.isConstOf ``EStateM || fn.isConstOf ``ExceptT || fn.isConstOf ``SailM ||
    fn.isConstOf ``SailME

partial def solveOkInv (facts : Array Expr) (g : MVarId) (depth : Nat := 0) :
    TacticM Unit := do
  if depth > 600 then throwError "ok_inv: depth limit reached at {g}"
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if (← try g.assumption; pure true catch _ => pure false) then return
    if !tgt.isAppOfArity ``OkInv 5 then
      if let some inst ← synthInstance? tgt then
        g.assign inst; return
      throwError "ok_inv: non-OkInv goal\n{tgt}"
    let P := tgt.appFn!.appArg!
    let m := tgt.appArg!.consumeMData
    if let .letE n t v b _ := m then
      if (← isMonadicType t) then
        -- Join point: prove `∀ args, OkInv P (v args)` once, then pass it as a fact into `b`!
        let jpGoal ← forallTelescope t fun xs _ => do
          let vApp := mkAppN v xs
          let invApp ← mkAppM ``OkInv #[P, vApp]
          mkForallFVars xs invApp
        let jpMVar ← mkFreshExprSyntheticOpaqueMVar jpGoal
        let jpBody ← introForalls jpMVar.mvarId!
        solveOkInv facts jpBody (depth + 1)
        let jpProof ← instantiateMVars jpMVar
        let forallTy ← withLocalDeclD n t fun x => do
          let hjpTy ← forallTelescope t fun ys _ => do
            let xApp := mkAppN x ys
            mkForallFVars ys (← mkAppM ``OkInv #[P, xApp])
          let bodyGoal := tgt.appFn!.app (b.instantiate1 x)
          mkForallFVars #[x] (mkForall `_hjp .default hjpTy bodyGoal)
        let sub ← mkFreshExprSyntheticOpaqueMVar forallTy
        g.assign (mkApp2 sub v jpProof)
        let (_, sg1) ← sub.mvarId!.intro1
        let (hjpFvar, sg2) ← sg1.intro1
        solveOkInv (facts.push (.fvar hjpFvar)) sg2 (depth + 1)
        return
      else
        let forallTy := mkForall n .default t (tgt.appFn!.app b)
        let sub ← mkFreshExprSyntheticOpaqueMVar forallTy
        g.assign (mkApp sub v)
        let (_, sg) ← sub.mvarId!.intro1
        solveOkInv facts sg (depth + 1)
        return
    let m ← if m.getAppFn.isProj then whnfI m else pure m.headBeta
    if m != tgt.appArg! then
      let g' ← g.change (tgt.appFn!.app m)
      solveOkInv facts g' (depth + 1)
      return
    let fn := m.getAppFn
    -- Try user-supplied facts (matching head const OR fvar for join points)
    for f in facts do
      let ft ← inferType f
      let (_, _, fbody) ← forallMetaTelescope ft
      let matchHeadOf (e : Expr) : Bool :=
        match fn, e.getAppFn with
        | .const c _, .const c' _ => c == c'
        | .fvar u, .fvar u' => u == u'
        | _, _ => false
      if fbody.isAppOfArity ``OkInv 5 then
        if matchHeadOf fbody.appArg! then
          if let some subs ← tryApplyExpr g f then
            for sg in subs do
              if !(← sg.isAssigned) then
                if (← try sg.assumption; pure true catch _ => pure false) then continue
                solveOkInv facts sg (depth + 1)
            return
      else if fbody.isAppOfArity ``Preserves 6 then
        if matchHeadOf fbody.appArg! then
          let proj := fbody.appFn!.appArg!
          let liftNm := if proj.isConstOf ``cfg5Proj then ``OkInv.of_cfg5 else ``OkInv.of_preserves
          if let some [sub] ← tryApplyConst g liftNm then
            if let some subs ← tryApplyExpr sub f then
              for sg in subs do
                if !(← sg.isAssigned) then
                  if (← try sg.assumption; pure true catch _ => pure false) then continue
                  solveOkInv facts sg (depth + 1)
              return
    let applyOne (lem : Name) : TacticM Bool := do
      if let some subs ← tryApplyConst g lem then
        for sg in subs do
          if !(← sg.isAssigned) then
            let sg' ← introForalls sg
            solveOkInv facts sg' (depth + 1)
        return true
      return false
    if let .const c _ := fn then
      match c with
      | ``EStateM.get | ``get | ``getThe =>
        if (← applyOne ``OkInv.get_inv) then return
      | ``EStateM.pure =>
        if (← applyOne ``OkInv.pure_inv) then return
      | ``ExceptT.pure =>
        if (← applyOne ``OkInv.except_pure_inv) then return
      | ``EStateM.throw =>
        if (← applyOne ``OkInv.throw_inv) then return
      | ``ExceptT.mk =>
        if (← applyOne ``OkInv.except_throw_inv) then return
      | ``SailME.throw | ``PreSail.PreSailME.throw =>
        if (← applyOne ``OkInv.sailME_throw_inv) then return
      | ``sailThrow =>
        if (← applyOne ``OkInv.sailThrow_inv) then return
      | ``ArmFull.assert | ``PreSail.assert =>
        if (← applyOne ``OkInv.assert_inv) then return
      | ``readReg | ``PreSail.readReg =>
        if (← applyOne ``OkInv.readReg_inv) then return
      | ``occLabel | ``PreSail.occLabel =>
        if (← applyOne ``OkInv.occLabel_dbg3_inv) then return
      | ``undefined_bitvector_at =>
        if (← applyOne ``OkInv.undef_bv_inv) then return
      | ``undefined_bool_at =>
        if (← applyOne ``OkInv.undef_bool_inv) then return
      | ``undefined_int_at =>
        if (← applyOne ``OkInv.undef_int_inv) then return
      | ``undefined_nat_at =>
        if (← applyOne ``OkInv.undef_nat_inv) then return
      | ``undefined_range_at =>
        if (← applyOne ``OkInv.undef_range_inv) then return
      | ``internal_pick_at =>
        if (← applyOne ``OkInv.internal_pick_inv) then return
      | ``SailME.run | ``PreSail.PreSailME.run =>
        if (← applyOne ``OkInv.sailME_run_inv) then return
      | ``ExceptT.lift =>
        if (← applyOne ``OkInv.except_lift_inv) then return
      | ``ExceptT.bind =>
        if (← applyOne ``OkInv.except_bind_inv) then return
      | ``EStateM.bind =>
        if (← applyOne ``OkInv.bind_inv) then return
      | ``ExceptT.map =>
        if (← applyOne ``OkInv.except_map_inv) then return
      | ``EStateM.map =>
        if (← applyOne ``OkInv.map_inv) then return
      | ``ite =>
        if (← applyOne ``OkInv.ite_inv) then return
      | ``dite =>
        if (← applyOne ``OkInv.dite_inv) then return
      | ``IntRange.forIn' =>
        let mTy ← inferType m
        if mTy.isAppOf ``ExceptT || mTy.isAppOf ``SailME then
          if (← applyOne ``OkInv.int_range_forIn'_except_inv) then return
        else
          if (← applyOne ``OkInv.int_range_forIn'_inv) then return
      | ``writeReg | ``PreSail.writeReg =>
        if let some [side] ← tryApplyConst g ``OkInv.writeReg_dbg3_inv then
          setGoals [side]
          evalTactic (← `(tactic| intro _; exact ⟨rfl, rfl, rfl⟩))
          return
      | _ => pure ()
      let cStr := c.toString
      if isMatcherCore (← getEnv) c || cStr.endsWith ".casesOn" || cStr.endsWith ".rec" then
        setGoals [g]
        evalTactic (← `(tactic| split))
        let gs ← getGoals
        for sg in gs do
          let sg' ← introForalls sg
          solveOkInv facts sg' (depth + 1)
        return
      if let some m' ← unfoldDefinition? m then
        let g' ← g.change (tgt.appFn!.app m')
        solveOkInv facts g' (depth + 1)
        return
    if m.isLambda then
      if (← applyOne ``OkInv.get_inv) then return
    throwError "ok_inv: cannot discharge\n{tgt}" 

syntax (name := okInvTactic) "ok_inv" "[" term,* "]" : tactic

@[tactic okInvTactic] def evalOkInv : Tactic := fun stx => do
  let factTerms := stx[2].getSepArgs
  let mut facts : Array Expr := #[]
  for t in factTerms do
    let e ← elabTerm t none
    facts := facts.push e
  let g ← getMainGoal
  solveOkInv facts g 0
  setGoals []

end
end IsaWitness.Std.Mem.CallFootprintOk
