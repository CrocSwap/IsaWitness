/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.EL0.Cone.C011
public noncomputable section
/-!
# `AArch64_SysRegWrite` keeps `EL0`

The generator proves this function in one pass, but its proof cache then reuses a subproof that
uses one `if` branch's hypothesis in the other branch, and the kernel rejects the result. Here the
body is split by hand: `if`s are split without a branch hypothesis (`iteE`), binds are split
(`bindE`), each join point `__do_jp` gets its own lemma (earliest first, so later ones can use it),
and only the leaves (no `if`) go to `z_prove`.
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.EL0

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

elab "zleaf" : tactic => do
  let t ← instantiateMVars (← getMainTarget)
  if hasMIte t then throwError "zleaf: has a monadic if"
  evalTactic (← `(tactic| z_prove))

/-- The computation `x` of a goal `ZP A B (ExceptT.run x)`, if it has that form. -/
meta def runArg? (t : Expr) : Option Expr :=
  let p := t.getAppArgs.back!
  if p.isAppOf ``ExceptT.run then some p.getAppArgs.back! else none

/-- One hand step, chosen by the head of the computation (no unification against the wrong
shape, which unfolds the whole body). -/
elab "zchain1" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  match runArg? t with
  | none =>
    if t.getAppArgs.back!.isAppOf ``ArmFull.SailME.run then
      evalTactic (← `(tactic| refine runSME zpClosedE _ ?_))
    else evalTactic (← `(tactic| zleaf))
  | some x =>
    let x := x.headBeta
    let f := x.getAppFn
    let lctx ← getLCtx
    let hasJP := x.hasAnyFVar fun v => match lctx.find? v with
      | some d => d.userName.eraseMacroScopes.toString.startsWith "__do_jp"
      | none => false
    if f.isFVar then throwError "zchain1: join point"
    else if x.isAppOfArity ``Bind.bind 6 && ((x.getArg! 4).find?
        (·.isConstOf ``ArmFull.Functions.AArch64_AutoGen_SysRegWriteRestoringXt)).isSome
        && ((← getLCtx).findFromUserName? `hop).isSome then
      let n := `IsaWitness.Std.MemModel.Bridge.EL0
      evalTactic (← `(tactic| refine $(mkIdent (n ++ `zp_bindE_noret)) _ _
        ($(mkIdent (n ++ `zp_liftE_noret)) _ ($(mkIdent (n ++ `rx_noret)) _ _ $(mkIdent `hop) _ _ _))))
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
      evalTactic (← `(tactic| rw [if_neg $(mkIdent `hnR)]))
    else if x.isAppOfArity ``ite 5 then
      evalTactic (← `(tactic| refine iteE zpClosedE _ _ _ ?_ ?_))
    else if x.isAppOfArity ``Bind.bind 6 && (hasMIte x || hasJP) then
      evalTactic (← `(tactic| refine bindE zpClosedE _ _ ?_ (fun _ => ?_)))
    else if x.isLet then evalTactic (← `(tactic| extract_lets))
    else if (← isMatcherApp x) then evalTactic (← `(tactic| split))
    else if hasMIte x || hasJP then throwError "zchain1: if or join point under {f}"
    else evalTactic (← `(tactic| zleaf))

/-- Join-point lemmas proved so far, and goals left unsolved inside them. -/
structure ZRefs where
  jpCache : IO.Ref (Std.HashMap FVarId Expr)
  parkedRef : IO.Ref (List MVarId)

/-- `ZP` applied to the goal's pre/postconditions and a new computation `p`. -/
meta def mkZPLike (t p : Expr) : MetaM Expr := do
  let bis ← forallTelescope (← inferType t.getAppFn) fun xs _ => xs.mapM (·.fvarId!.getBinderInfo)
  let targs := t.getAppArgs
  let lastE := (List.range bis.size).reverse.find? (fun i => bis[i]!.isExplicit) |>.getD 0
  mkAppOptM ``ZP ((List.range bis.size).toArray.map fun i =>
    if i == lastE then some p else if bis[i]!.isExplicit then some targs[i]! else none)

mutual
/-- The lemma `∀ a, ZP A B (j a).run` for the join point `j`, proved on first use, in `j`'s own
context (so the proof is in scope wherever `j` is). -/
meta partial def jpLemma (R : ZRefs) (t : Expr) (j : FVarId) : TacticM Expr := do
  if let some pf := (← R.jpCache.get).get? j then return pf
  let d ← j.getDecl
  let some v := d.value? | throwError "zhyp: not a let"
  let lctx ← getLCtx
  let lctx' := lctx.foldl (init := ({} : LocalContext)) fun acc e =>
    if e.index ≤ d.index then acc.addDecl e else acc
  let (pf, pg) ← withLCtx lctx' (← getLocalInstances) do
    let (stmt, n) ← forallTelescope d.type fun as _ => do
      return (← mkForallFVars as (← mkZPLike t (← mkAppM ``ExceptT.run #[mkAppN d.toExpr as])),
        as.size)
    let pf ← mkFreshExprSyntheticOpaqueMVar stmt
    let (_, pg) ← pf.mvarId!.introN n
    let pt ← pg.getType
    let pg ← pg.withContext do pg.replaceTargetDefEq (← Core.betaReduce (pt.replaceFVar d.toExpr v))
    return (pf, pg)
  R.jpCache.modify (·.insert j pf)
  let saved ← getGoals
  setGoals [pg]
  let t0 ← IO.monoMsNow
  let left ← zchainList R
  IO.eprintln s!"zjp {d.userName.eraseMacroScopes}: {(← IO.monoMsNow) - t0} ms, {left.length} left"
  R.parkedRef.modify (· ++ left)
  setGoals saved
  return pf

/-- A goal `ZP A B (ExceptT.run (j xs))`, `j` a join point: its lemma. -/
meta partial def zhypT (R : ZRefs) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := runArg? t | throwError "zhyp: not a run"
  let .fvar j := x.getAppFn | throwError "zhyp: not a join point"
  let pf ← jpLemma R t j
  closeMainGoal `zhyp (mkAppN pf x.getAppArgs)

/-- Run hand steps on all goals; return the unsolved ones. -/
meta partial def zchainList (R : ZRefs) : TacticM (List MVarId) := do
  let mut work ← getGoals
  let mut left : List MVarId := []
  while !work.isEmpty do
    let g := work.head!
    work := work.tail
    if ← g.isAssigned then continue
    setGoals [g]
    try evalTactic (← `(tactic| extract_lets)) catch _ => pure ()
    let main ← getMainGoal
    let t0 ← IO.monoMsNow
    let isJP ← main.withContext do
      let t ← instantiateMVars (← main.getType)
      pure <| match runArg? t with
        | some x => x.headBeta.getAppFn.isFVar
        | none => false
    let ok ← try
        if isJP then zhypT R else evalTactic (← `(tactic| zchain1))
        pure true
      catch _ => pure false
    let dt := (← IO.monoMsNow) - t0
    if dt > 2000 then IO.eprintln s!"zchain1 slow {dt} ms ok={ok}"
    if ok then work := (← getGoals) ++ work else left := left ++ [main]
  return left
end

elab "zchain" : tactic => do
  let t0 ← IO.monoMsNow
  let R : ZRefs := ⟨← IO.mkRef {}, ← IO.mkRef []⟩
  let left0 ← zchainList R
  let left := left0 ++ (← R.parkedRef.get)
  logInfo m!"zchain: {left.length} left ({(← IO.monoMsNow) - t0} ms)"
  setGoals left

/-! ## The RMR writes do not return from EL0 -/

theorem zp_bindE_noret {A B : St → Prop} {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β)
    (h : ZP A FF x.run) : ZP A B (x >>= f).run := by
  show ZP A B (x.run >>= ExceptT.bindCont f)
  exact zp_bind_noret _ _ h

theorem zp_liftE_noret {A : St → Prop} {ε α : Type} (m : M α) (h : ZP A FF m) :
    ZP A FF (liftM m : ExceptT ε M α).run := by
  show ZP A FF (m >>= fun a => pure (Except.ok a))
  exact zp_bind_noret _ _ h

set_option hygiene false in
/-- A PSTATE read from `EL0`, then the `EL` comparisons evaluated. -/
macro "zel" : tactic => `(tactic| (
  try extract_lets
  try simp only [bind_assoc, pure_bind]
  refine zp_readPSTATE_bind _ (fun w hEL _ => ?_)
  simp (config := { decide := true }) only [hEL, ArmFull.Functions.EL1, ArmFull.Functions.EL2,
    ArmFull.Functions.EL3, Bool.false_and, Bool.and_false, ite_false, ite_true, pure_bind,
    bind_assoc, Bool.false_eq_true]))

theorem rmr1_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    ZP EL0 FF (RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el a b c d e t : M Unit) := by
  unfold RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6
  zel
  exact zp_throw _

theorem rmr3_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    ZP EL0 FF (RMR_EL3_SysRegWrite_d2303115883d7964 el a b c d e t : M Unit) := by
  unfold RMR_EL3_SysRegWrite_d2303115883d7964
  zel
  exact zp_throw _

theorem rmr2_noret (el : BitVec 2) (a b c d e : _) (t : Int) :
    ZP EL0 FF (RMR_EL2_SysRegWrite_fb0b01388c042301 el a b c d e t : M Unit) := by
  unfold RMR_EL2_SysRegWrite_fb0b01388c042301
  simp only [bind_assoc, pure_bind]
  refine zp_bind EL0 _ _ (zp_readReg _ rs_EE) (fun _ => ?_)
  zel
  zel
  exact zp_throw _

set_option hygiene false in
/-- Evaluate the system-register dispatch on concrete RMR operands. -/
macro "zdisp" : tactic => `(tactic| (
  simp (config := { decide := true }) only [AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0, AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2, AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4, Bool.and_true, Bool.and_false, Bool.true_and,
    Bool.false_and, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, ite_true, ite_false,
    beq_self_eq_true, bind_assoc, pure_bind, Bool.false_eq_true]))

theorem rx_noret (el : BitVec 2) (op1 : Int) (hop : (op1 = 6 ∨ op1 = 4) ∨ op1 = 0) (t : Int)
    (rx : Bool) (tx : BitVec 64) :
    ZP EL0 FF (AArch64_AutoGen_SysRegWriteRestoringXt el (integer_subrange 3 1 0)
      (integer_subrange op1 2 0) (integer_subrange 12 3 0) (integer_subrange 2 2 0)
      (integer_subrange 0 3 0) t rx tx : M Unit) := by
  unfold AArch64_AutoGen_SysRegWriteRestoringXt sailTryCatch
  refine zp_tryCatch imp_ET _ _ ?_ (fun x => ?_)
  · have e0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
    have e1 : integer_subrange (12 : Int) 3 0 = 12#4 := rfl
    have e2 : integer_subrange (2 : Int) 2 0 = 2#3 := rfl
    have e3 : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
    rw [e0, e1, e2, e3]
    rcases hop with (rfl | rfl) | rfl
    · have e : integer_subrange (6 : Int) 2 0 = 6#3 := rfl
      rw [e]; zdisp
      exact zp_bind_noret _ _ (rmr3_noret _ _ _ _ _ _ _)
    · have e : integer_subrange (4 : Int) 2 0 = 4#3 := rfl
      rw [e]; zdisp
      exact zp_bind_noret _ _ (rmr2_noret _ _ _ _ _ _ _)
    · have e : integer_subrange (0 : Int) 2 0 = 0#3 := rfl
      rw [e]; zdisp
      exact zp_bind_noret _ _ (rmr1_noret _ _ _ _ _ _ _)
  · rcases x with _ | u <;> try exact zp_throw _
    dsimp only
    unfold sailThrow
    split
    · exact zp_bind TT _ _ (by z_prove) (fun _ => zp_throw _)
    · exact zp_throw _

set_option maxHeartbeats 0 in
theorem Gen.ArmFull.Functions.AArch64_SysRegWrite (op0 op1 crn crm op2 t : Int) :
    ZP EL0 EL0 (_root_.ArmFull.Functions.AArch64_SysRegWrite op0 op1 crn crm op2 t : M Unit) := by
  by_cases hR : (((((op0 == 3) && ((crn == (BitVec.toNat 0xC#4)) : Bool)) &&
      (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) = true
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hR
    obtain ⟨⟨⟨⟨rfl, hc⟩, hop⟩, rfl⟩, rfl⟩ := hR
    have h12 : crn = 12 := by rw [hc]; rfl
    subst h12
    unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
    refine runSME zpClosedE _ ?_
    zchain
  unfold _root_.ArmFull.Functions.AArch64_SysRegWrite
  refine runSME zpClosedE _ ?_
  zchain

#print axioms Gen.ArmFull.Functions.AArch64_SysRegWrite

end IsaWitness.Std.MemModel.Bridge.EL0
