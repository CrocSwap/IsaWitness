/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C012
public noncomputable section
/-!
# `AArch64_SysRegWrite` keeps `EL0`

The generator proves this function in one pass, but its proof cache then reuses a subproof that
uses one `if` branch's hypothesis in the other branch, and the kernel rejects the result. Here the
body is split by hand: `if`s are split without a branch hypothesis (`iteE`), binds are split
(`bindE`), each join point `__do_jp` gets its own lemma (earliest first, so later ones can use it),
and only the leaves (no `if`) go to `o_prove`.
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

set_option Elab.async false
set_option maxRecDepth 100000

open IsaWitness.Std.MemModel.Bridge.EL0

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins


theorem origS_bindE_EX {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β)
    (hx : OrigS OEL0S OEL0S OEL0S x.run)
    (hf : ∀ a, OrigS OEL0S OEL0S OTT (f a).run) :
    OrigS OEL0S OEL0S OTT (x >>= f).run := by
  show OrigS OEL0S OEL0S OTT (x.run >>= ExceptT.bindCont f)
  refine origS_bind OEL0S _ _ hx (fun r => ?_)
  cases r with
  | error _ => exact origS_weaken _ (origS_pure _ ors_oel0S) (oimp_refl OEL0S) oel0S_imp_tt
  | ok a => exact hf a

theorem origS_iteE_EX {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε M α)
    (hp : OrigS OEL0S OEL0S OTT p.run) (hq : OrigS OEL0S OEL0S OTT q.run) :
    OrigS OEL0S OEL0S OTT (@ite _ c inst p q).run := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem ni_liftM_any {α β : Type} (m : M β) :
    EL0.NI (liftM m : ExceptT (Sail.Error ArmFull.exception ⊕ α) M β).run := by
  intro u e t h
  change (EStateM.bind m (fun a => EStateM.pure (Except.ok a))) u = .ok (.error (Sum.inl e)) t at h
  dsimp only [EStateM.bind, EStateM.pure] at h
  cases hm : m u with
  | error _ _ => rw [hm] at h; cases h
  | ok a s => rw [hm] at h; cases h



meta partial def solveNI (cache : IO.Ref (Std.HashMap FVarId Expr)) (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  setGoals [g]
  try evalTactic (← `(tactic| extract_lets)) catch _ => pure ()
  let g ← getMainGoal
  let t ← g.withContext do instantiateMVars (← g.getType)
  let p := t.getAppArgs.back!
  unless p.isAppOf ``ExceptT.run do throwError "solveNI: not ExceptT.run: {t}"
  let x := p.getAppArgs.back!.headBeta
  if let .fvar j := x.getAppFn then
    let pf ← match (← cache.get).get? j with
      | some pf => pure pf
      | none => g.withContext do
        let d ← j.getDecl
        let some v := d.value? | throwError "solveNI: not a let"
        let lctx ← getLCtx
        let lctx2 := lctx.foldl (init := ({} : LocalContext)) fun acc e =>
          if e.index ≤ d.index then acc.addDecl e else acc
        let (pf, pg) ← withLCtx lctx2 (← getLocalInstances) do
          let (stmt, n) ← forallTelescope d.type fun as _ => do
            let body ← mkAppM ``EL0.NI #[← mkAppM ``ExceptT.run #[mkAppN d.toExpr as]]
            return (← mkForallFVars as body, as.size)
          let pf ← mkFreshExprSyntheticOpaqueMVar stmt
          let (_, pg) ← pf.mvarId!.introN n
          let pt ← pg.getType
          let pg ← pg.withContext do pg.replaceTargetDefEq (← Core.betaReduce (pt.replaceFVar d.toExpr v))
          return (pf, pg)
        cache.modify (·.insert j pf)
        let saved ← getGoals
        solveNI cache pg
        setGoals saved
        pure pf
    closeMainGoal `solveNI (mkAppN pf x.getAppArgs)
    return
  if x.isAppOfArity ``Bind.bind 6 then
    evalTactic (← `(tactic| refine EL0.ni_bindE _ _ ?_ (fun _ => ?_)))
    for sub in ← getGoals do solveNI cache sub
  else if x.isAppOfArity ``ite 5 then
    evalTactic (← `(tactic| refine EL0.ni_iteE _ _ _ (fun _ => ?_) (fun _ => ?_)))
    for sub in ← getGoals do solveNI cache sub
  else if x.isAppOfArity ``dite 5 then
    evalTactic (← `(tactic| refine EL0.ni_diteE _ _ _ (fun _ => ?_) (fun _ => ?_)))
    for sub in ← getGoals do solveNI cache sub
  else if (← isMatcherApp x) then
    evalTactic (← `(tactic| split))
    for sub in ← getGoals do solveNI cache sub
  else if x.isAppOfArity ``Pure.pure 4 then
    evalTactic (← `(tactic| exact EL0.ni_pureE _))
  else if x.isAppOf ``liftM || x.isAppOf ``MonadLiftT.monadLift || x.isAppOf ``ExceptT.lift then
    evalTactic (← `(tactic| exact ni_liftM_any _))
  else if x.isAppOf ``MonadExcept.throw || x.isAppOf ``MonadExceptOf.throw then
    evalTactic (← `(tactic| (refine EL0.ni_throw _ ?_; intro _ h; cases h)))
  else
    evalTactic (← `(tactic| first | exact EL0.ni_liftE _ | exact ni_liftM_any _ | exact EL0.ni_pureE _ | exact EL0.ni_throwSME _ | exact EL0.ni_throwM _ | (refine EL0.ni_throw _ ?_; intro e he; cases he; rfl)))

elab "ni_direct" : tactic => do
  let cache ← IO.mkRef {}
  solveNI cache (← getMainGoal)

theorem origS_weaken_ET {α : Type} {p : M α} (h : OrigS OEL0S OTT OTT p) :
    OrigS OEL0S OEL0S OTT p :=
  origS_weaken _ h oel0S_imp_tt (oimp_refl OTT)

theorem origS_weaken_EE_ET {α : Type} {p : M α} (h : OrigS OEL0S OEL0S OEL0S p) :
    OrigS OEL0S OEL0S OTT p :=
  origS_weaken _ h (oimp_refl OEL0S) oel0S_imp_tt

/-- A monadic `if` (its type is a Sail/`ExceptT` computation). -/
meta def isMIte (x : Expr) : Bool :=
  (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) &&
    (let ty := x.getArg! 0
     match ty.getAppFn.constName? with
     | some n => let s := n.toString
                 (s.splitOn "SailM").length > 1 || (s.splitOn "ExceptT").length > 1 ||
                   (s.splitOn "PreSail").length > 1 || (s.splitOn "Kit.Closure.M").length > 1
     | none => false)

meta def hasMIte (e : Expr) : Bool := (e.find? isMIte).isSome

elab "mr_direct" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let t ← whnfR t
  unless t.isAppOfArity ``IsaWitness.Std.MemModel.Bridge.MemReify 2 do
    throwError "mr_direct: expected MemReify, got {t}"
  let pf ← Direct.buildMR (t.getArg! 1) (t.getArg! 0)
  closeMainGoal `mr_direct pf

#o_soft
#o_hb 5000000
theorem Gen.ArmFull.Functions.HFGRTR_EL2_SysRegWrite_fa73b98f16c9efee
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4)
    (op2 : BitVec 3) (CRm : BitVec 4) (t : Int) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.HFGRTR_EL2_SysRegWrite_fa73b98f16c9efee el op0 op1 CRn op2 CRm t) := by
  unfold _root_.ArmFull.Functions.HFGRTR_EL2_SysRegWrite_fa73b98f16c9efee
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.EDSCR_read ()) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  simp (config := { decide := true }) only [hEL, ite_true]
  exact origS_throw _ (othrowOK_E _ _)

#o_direct_fn ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg4
#o_direct_fn ArmFull.Functions.AArch64_AutoGen_SysRegWrite
#o_direct_fn ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt

elab "oleaf" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if hasMIte t then throwError "oleaf: has a monadic if"
  evalTactic (← `(tactic| o_prove))

/-- The computation `x` of a goal `OrigS OEL0S A B (ExceptT.run x)`, if it has that form. -/
meta def runArg? (t : Expr) : Option Expr :=
  let p := t.getAppArgs.back!
  if p.isAppOf ``ExceptT.run then some p.getAppArgs.back! else none

/-- One hand step, chosen by the head of the computation (no unification against the wrong
shape, which unfolds the whole body). -/
elab "ochain1" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  match runArg? t with
  | none =>
    if t.getAppArgs.back!.isAppOf ``ArmFull.SailME.run then
      evalTactic (← `(tactic| refine EL0.runSME origSClosedES _ ?_ origS_throwAllE))
    else evalTactic (← `(tactic| oleaf))
  | some x =>
    let x := x.headBeta
    let f := x.getAppFn
    let lctx ← getLCtx
    let hasJP := x.hasAnyFVar fun v => match lctx.find? v with
      | some d => d.userName.eraseMacroScopes.toString.startsWith "__do_jp"
      | none => false
    if f.isFVar then throwError "ochain1: join point"
    else if x.isAppOfArity ``Bind.bind 6 && ((x.getArg! 4).find?
        (·.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt)).isSome
        && ((← getLCtx).findFromUserName? `hop).isSome then
      let n := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
      evalTactic (← `(tactic| refine $(mkIdent (n ++ `origS_bindE_noret)) _ _
        ($(mkIdent (n ++ `origS_liftE_noret)) _ ($(mkIdent (n ++ `os_rx_noret)) _ _ $(mkIdent `hop) _ _ _)) (fun _ => by mr_direct)))
    else if x.isAppOfArity ``Bind.bind 6 && ((x.getArg! 4).find?
        (·.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt)).isSome
        && ((← getLCtx).findFromUserName? `hOS_eq).isSome then
      let n := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
      evalTactic (← `(tactic| refine $(mkIdent (n ++ `origS_bindE_noret)) _ _
        ($(mkIdent (n ++ `origS_liftE_noret)) _ ($(mkIdent (n ++ `rx_oslar_noret)) _ _ _ _)) (fun _ => by mr_direct)))
    else if x.isAppOfArity ``ite 5 && ((x.getArg! 3).find? (·.isConstOf ``ArmFull.Functions.CheckOSUnlockCatch)).isSome
        && ((← getLCtx).findFromUserName? `hOS).isSome then
      evalTactic (← `(tactic| rw [ite_cond_eq_false _ _ (eq_false $(mkIdent `hOS))]))
    else if x.isAppOfArity ``ite 5 && ((x.getArg! 3).find? (·.isConstOf ``ArmFull.Functions.TakeReset)).isSome
        && ((← getLCtx).findFromUserName? `hR).isSome then
      -- the RMR reset branch, off by `hR`
      let c := x.getArg! 1
      let hn ← mkFreshExprMVar (mkNot c)
      let saved ← getGoals
      setGoals [hn.mvarId!]
      evalTactic (← `(tactic| (intro hc; rw [Bool.and_eq_true] at hc; exact $(mkIdent `hR) hc.1)))
      setGoals saved
      let g ← getMainGoal
      let (_, g) ← (← g.assert `hnR (mkNot c) hn).intro1P
      replaceMainGoal [g]
      evalTactic (← `(tactic| rw [ite_cond_eq_false _ _ (eq_false $(mkIdent `hnR))]))
    else if x.isAppOfArity ``ite 5 then
      let args := t.getAppArgs
      if args[1]!.isConstOf ``OTT then
        evalTactic (← `(tactic| refine EL0.iteE origSClosedTS _ _ _ ?_ ?_))
      else if args[2]!.isConstOf ``OTT then
        evalTactic (← `(tactic| refine origS_iteE_EX _ _ _ ?_ ?_))
      else
        evalTactic (← `(tactic| refine EL0.iteE origSClosedES _ _ _ ?_ ?_))
    else if x.isAppOfArity ``Bind.bind 6 && (hasMIte x || hasJP) then
      let args := t.getAppArgs
      if args[1]!.isConstOf ``OTT then
        evalTactic (← `(tactic| refine EL0.bindE origSClosedTS _ _ ?_ (fun _ => ?_)))
      else if args[2]!.isConstOf ``OTT then
        if ((x.getArg! 4).find? (·.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt)).isSome then
          evalTactic (← `(tactic| refine origS_bindE_EX _ _ ?_ (fun _ => origS_weaken_ET ?_)))
        else
          evalTactic (← `(tactic| refine origS_bindE_EX _ _ ?_ (fun _ => ?_)))
      else
        evalTactic (← `(tactic| refine EL0.bindE origSClosedES _ _ ?_ (fun _ => ?_)))
    else if x.isLet then evalTactic (← `(tactic| extract_lets))
    else if (← isMatcherApp x) then evalTactic (← `(tactic| split))
    else if hasMIte x || hasJP then throwError "ochain1: if or join point under {f}"
    else evalTactic (← `(tactic| oleaf))

/-- Join-point lemmas proved so far, and goals left unsolved inside them. -/
structure ORefs where
  jpCache : IO.Ref (Std.HashMap FVarId Expr)
  parkedRef : IO.Ref (List MVarId)

/-- `ZP` applied to the goal's pre/postconditions and a new computation `p`. -/
meta def mkOrigSLike (t p : Expr) : MetaM Expr := do
  let bis ← forallTelescope (← inferType t.getAppFn) fun xs _ => xs.mapM (·.fvarId!.getBinderInfo)
  let targs := t.getAppArgs
  let lastE := (List.range bis.size).reverse.find? (fun i => bis[i]!.isExplicit) |>.getD 0
  mkAppOptM ``OrigS ((List.range bis.size).toArray.map fun i =>
    if i == lastE then some p else if bis[i]!.isExplicit then some targs[i]! else none)

mutual
/-- The lemma `∀ a, OrigS OEL0S A B (j a).run` for the join point `j`, proved on first use, in `j`'s own
context (so the proof is in scope wherever `j` is). -/
meta partial def jpLemma (R : ORefs) (t : Expr) (j : FVarId) : TacticM Expr := do
  if let some pf := (← R.jpCache.get).get? j then return pf
  let d ← j.getDecl
  let some v := d.value? | throwError "ohyp: not a let"
  let lctx ← getLCtx
  let lctx' := lctx.foldl (init := ({} : LocalContext)) fun acc e =>
    if e.index ≤ d.index then acc.addDecl e else acc
  let (pf, pg) ← withLCtx lctx' (← getLocalInstances) do
    let (stmt, n) ← forallTelescope d.type fun as _ => do
      return (← mkForallFVars as (← mkOrigSLike t (← mkAppM ``ExceptT.run #[mkAppN d.toExpr as])),
        as.size)
    let pf ← mkFreshExprSyntheticOpaqueMVar stmt
    let (_, pg) ← pf.mvarId!.introN n
    let pt ← pg.getType
    let pg ← pg.withContext do pg.replaceTargetDefEq (← Core.betaReduce (pt.replaceFVar d.toExpr v))
    return (pf, pg)
  R.jpCache.modify (·.insert j pf)
  let saved ← getGoals
  setGoals [pg]
  let left ← ochainList R
  R.parkedRef.modify (· ++ left)
  setGoals saved
  return pf

/-- A goal `OrigS OEL0S A B (ExceptT.run (j xs))`, `j` a join point: its lemma. -/
meta partial def ohypT (R : ORefs) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := runArg? t | throwError "ohyp: not a run"
  let .fvar j := x.getAppFn | throwError "ohyp: not a join point"
  let pf ← jpLemma R t j
  closeMainGoal `ohyp (mkAppN pf x.getAppArgs)

/-- Run hand steps on all goals; return the unsolved ones. -/
meta partial def ochainList (R : ORefs) : TacticM (List MVarId) := do
  let mut work ← getGoals
  let mut left : List MVarId := []
  while !work.isEmpty do
    let g := work.head!
    work := work.tail
    if ← g.isAssigned then continue
    setGoals [g]
    try evalTactic (← `(tactic| extract_lets)) catch _ => pure ()
    let main ← getMainGoal
    let isJP ← main.withContext do
      let t ← instantiateMVars (← main.getType)
      pure <| match runArg? t with
        | some x => x.headBeta.getAppFn.isFVar
        | none => false
    let ok ← try
        if isJP then ohypT R else evalTactic (← `(tactic| ochain1))
        pure true
      catch _ => pure false
    if ok then work := (← getGoals) ++ work else left := left ++ [main]
  return left
end

elab "ochain" : tactic => do
  let R : ORefs := ⟨← IO.mkRef {}, ← IO.mkRef []⟩
  let left0 ← ochainList R
  let left := left0 ++ (← R.parkedRef.get)
  setGoals left

/-! ## The RMR writes do not return from EL0 -/

theorem origS_bindE_noret {A B : OPred} {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β)
    (h : OrigS OEL0S A OFF x.run) (hmrf : ∀ a, MemReify (f a).run) : OrigS OEL0S A B (x >>= f).run := by
  show OrigS OEL0S A B (x.run >>= ExceptT.bindCont f)
  exact origS_bind_noret _ _ h (fun r => by cases r with | error _ => exact mr_pure _ | ok a => exact hmrf a)

theorem origS_liftE_noret {A : OPred} {ε α : Type} (m : M α) (h : OrigS OEL0S A OFF m) :
    OrigS OEL0S A OFF (liftM m : ExceptT ε M α).run := by
  show OrigS OEL0S A OFF (m >>= fun a => pure (Except.ok a))
  exact origS_bind_noret _ _ h (fun _ => mr_pure _)

set_option hygiene false in
/-- A PSTATE read from `EL0`, then the `EL` comparisons evaluated. -/
macro "oel" : tactic => `(tactic| (
  try extract_lets
  try simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  simp (config := { decide := true }) only [hEL, ArmFull.Functions.EL1, ArmFull.Functions.EL2,
    ArmFull.Functions.EL3, Bool.false_and, Bool.and_false, ite_false, ite_true, pure_bind,
    bind_assoc, Bool.false_eq_true]))

theorem os_rmr1_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    OrigS OEL0S OEL0S OFF (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el a b c d e t : M Unit) := by
  unfold RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
  oel
  exact origS_throw _ (othrowOK_E _ _)

theorem os_rmr3_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    OrigS OEL0S OEL0S OFF (RMR_EL3_SysRegWrite_d2303115883d7964 el a b c d e t : M Unit) := by
  unfold RMR_EL3_SysRegWrite_d2303115883d7964
  oel
  exact origS_throw _ (othrowOK_E _ _)

theorem os_rmr2_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    OrigS OEL0S OEL0S OFF (RMR_EL2_SysRegWrite_fb0b01388c042301 el a b c d e t : M Unit) := by
  unfold RMR_EL2_SysRegWrite_fb0b01388c042301
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  oel
  oel
  exact origS_throw _ (othrowOK_E _ _)

set_option hygiene false in
/-- Evaluate the system-register dispatch on concrete RMR operands. -/
macro "odisp" : tactic => `(tactic| (
  simp (config := { decide := true }) only [AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0, AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2, AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, ite_true, ite_false,
    beq_self_eq_true, bind_assoc, pure_bind, Bool.false_eq_true]))

theorem os_rx_noret (el : BitVec 2) (op1 : Int) (hop : (op1 = 6 ∨ op1 = 4) ∨ op1 = 0) (t : Int)
    (rx : Bool) (tx : BitVec 64) :
    OrigS OEL0S OEL0S OFF (AArch64_AutoGen_SysRegWriteRestoringXt el (integer_subrange 3 1 0)
      (integer_subrange op1 2 0) (integer_subrange 12 3 0) (integer_subrange 2 2 0)
      (integer_subrange 0 3 0) t rx tx : M Unit) := by
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  refine origS_sailTryCatch oel0S_imp_tt _ _ ?_ (fun u hu => ?_) (fun u hu => ?_)
  · have e0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
    have e1 : integer_subrange (12 : Int) 3 0 = 12#4 := rfl
    have e2 : integer_subrange (2 : Int) 2 0 = 2#3 := rfl
    have e3 : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
    rw [e0, e1, e2, e3]
    rcases hop with (rfl | rfl) | rfl
    · have e : integer_subrange (6 : Int) 2 0 = 6#3 := rfl
      rw [e]; odisp
      exact origS_bind_noret _ _ (os_rmr3_noret _ _ _ _ _ _ _) (fun _ => by mr_auto)
    · have e : integer_subrange (4 : Int) 2 0 = 4#3 := rfl
      rw [e]; odisp
      exact origS_bind_noret _ _ (os_rmr2_noret _ _ _ _ _ _ _) (fun _ => by mr_auto)
    · have e : integer_subrange (0 : Int) 2 0 = 0#3 := rfl
      rw [e]; odisp
      exact origS_bind_noret _ _ (os_rmr1_noret _ _ _ _ _ _ _) (fun _ => by mr_auto)
  · dsimp only
    unfold sailThrow
    split
    · exact origS_bind OTT _ _ (by o_prove) (fun _ => origS_throw _ (othrowOK_N _ _ _ hu))
    · exact origS_throw _ (othrowOK_N _ _ _ hu)
  · dsimp only
    unfold sailThrow
    split
    · exact origS_bind OEL0S _ _ (by o_prove) (fun _ => origS_throw _ (othrowOK_E _ _))
    · exact origS_throw _ (othrowOK_E _ _)

theorem oslar_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    OrigS OEL0S OEL0S OFF (OSLAR_EL1_SysRegWrite_749a6107662da2a0 el a b c d e t : M Unit) := by
  unfold OSLAR_EL1_SysRegWrite_749a6107662da2a0
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.EDSCR_read ()) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (origS_readReg _ ors_oel0S) (fun _ => ?_)
  simp (config := { decide := true }) only [hEL, beq_self_eq_true, ite_true]
  exact origS_throw _ (othrowOK_E _ _)

theorem rx_oslar_noret (el : BitVec 2) (t : Int) (rx : Bool) (tx : BitVec 64) :
    OrigS OEL0S OEL0S OFF (AArch64_AutoGen_SysRegWriteRestoringXt el (integer_subrange 2 1 0)
      (integer_subrange 0 2 0) (integer_subrange 1 3 0) (integer_subrange 4 2 0)
      (integer_subrange 0 3 0) t rx tx : M Unit) := by
  unfold AArch64_AutoGen_SysRegWriteRestoringXt
  refine origS_sailTryCatch oel0S_imp_tt _ _ ?_ (fun u hu => ?_) (fun u hu => ?_)
  · have e0 : integer_subrange (2 : Int) 1 0 = 2#2 := rfl
    have e1 : integer_subrange (0 : Int) 2 0 = 0#3 := rfl
    have e2 : integer_subrange (1 : Int) 3 0 = 1#4 := rfl
    have e3 : integer_subrange (4 : Int) 2 0 = 4#3 := rfl
    have e4 : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
    rw [e0, e1, e2, e3, e4]; odisp
    exact origS_bind_noret _ _ (oslar_noret _ _ _ _ _ _ _) (fun _ => by mr_auto)
  · dsimp only
    unfold sailThrow
    split
    · exact origS_bind OTT _ _ (by o_prove) (fun _ => origS_throw _ (othrowOK_N _ _ _ hu))
    · exact origS_throw _ (othrowOK_N _ _ _ hu)
  · dsimp only
    unfold sailThrow
    split
    · exact origS_bind OEL0S _ _ (by o_prove) (fun _ => origS_throw _ (othrowOK_E _ _))
    · exact origS_throw _ (othrowOK_E _ _)

set_option maxHeartbeats 0 in
theorem GenX.ArmFull.Functions.AArch64_SysRegWrite (op0 op1 crn crm op2 t : Int) :
    OrigS OEL0S OEL0S OTT (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t : M Unit) := by
  by_cases hR : (((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) &&
      (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) = true
  · refine origS_weaken_EE_ET ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hR
    obtain ⟨⟨⟨⟨rfl, hc⟩, hop⟩, rfl⟩, rfl⟩ := hR
    have h12 : crn = 12 := by rw [hc]; rfl
    subst h12
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    refine EL0.runSME origSClosedES _ ?_ origS_throwAllE
    ochain
  by_cases hOS : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) = true
  · refine origS_weaken_EE_ET ?_
    have hOS_eq : True := trivial
    simp only [Bool.and_eq_true, beq_iff_eq] at hOS
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hOS
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    refine EL0.runSME origSClosedES _ ?_ origS_throwAllE
    ochain
  unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
  refine origS_runSME_ni _ ?_ (by ni_direct) ors_TT
  ochain

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
