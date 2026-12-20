/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C015a
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SysRegWrite
public meta import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SysRegWrite
public noncomputable section
/-!
# `AArch64_SysRegRead` keeps `OrigS OEL0S OEL0S OTT`
-/

open Lean Meta Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge.EL0

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

private meta def hasMIteR (e : Expr) : Bool :=
  hasMIte e || (e.find? (·.isAppOf ``ArmFull.Functions.DBGDSCRint_read)).isSome

private meta def runArgR? (t : Expr) : Option Expr := do
  let p := t.getAppArgs.back!
  guard (p.isAppOf ``ExceptT.run)
  return p.getAppArgs.back!

elab "ochainR1" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := runArgR? t | evalTactic (← `(tactic| oleaf)); return
  let x := x.headBeta
  let f := x.getAppFn
  let lctx ← getLCtx
  let hasJP := x.hasAnyFVar fun v => match lctx.find? v with
    | some d => d.userName.eraseMacroScopes.toString.startsWith "__do_jp"
    | none => false
  if f.isFVar then throwError "ochainR1: join point"
  else if x.isAppOfArity ``ite 5 then
    let args := t.getAppArgs
    if args[1]!.isConstOf ``OTT then
      evalTactic (← `(tactic| refine EL0.iteE origSClosedTS _ _ _ ?_ ?_))
    else if args[2]!.isConstOf ``OTT then
      evalTactic (← `(tactic| refine origS_iteE_EX _ _ _ ?_ ?_))
    else
      evalTactic (← `(tactic| refine EL0.iteE origSClosedES _ _ _ ?_ ?_))
  else if x.isAppOfArity ``Bind.bind 6 && (hasMIteR x || hasJP) then
    let args := t.getAppArgs
    if args[1]!.isConstOf ``OTT then
      evalTactic (← `(tactic| refine EL0.bindE origSClosedTS _ _ ?_ (fun _ => ?_)))
    else if args[2]!.isConstOf ``OTT then
      if ((x.getArg! 4).find? (·.isConstOf ``ArmFull.Functions.DBGDSCRint_read)).isSome then
        evalTactic (← `(tactic| refine origS_weaken_ET (EL0.bindE origSClosedTS _ _ ?_ (fun _ => ?_))))
      else
        evalTactic (← `(tactic| refine origS_bindE_EX _ _ ?_ (fun _ => ?_)))
    else
      evalTactic (← `(tactic| refine EL0.bindE origSClosedES _ _ ?_ (fun _ => ?_)))
  else if x.isLet then evalTactic (← `(tactic| extract_lets))
  else if (← isMatcherApp x) then evalTactic (← `(tactic| split))
  else if hasMIteR x || hasJP then throwError "ochainR1: if or join point under {f}"
  else evalTactic (← `(tactic| oleaf))

mutual
private meta partial def jpLemmaR (R : ORefs) (t : Expr) (j : FVarId) : TacticM Expr := do
  if let some pf := (← R.jpCache.get).get? j then return pf
  let d ← j.getDecl
  let some v := d.value? | throwError "ohypR: not a let"
  let lctx ← getLCtx
  let lctx2 := lctx.foldl (init := ({} : LocalContext)) fun acc e =>
    if e.index ≤ d.index then acc.addDecl e else acc
  let (pf, pg) ← withLCtx lctx2 (← getLocalInstances) do
    let (stmt, n) ← forallTelescope d.type fun as _ => do
      let body ← mkOrigSLike t (← mkAppM ``ExceptT.run #[mkAppN d.toExpr as])
      return (← mkForallFVars as body, as.size)
    let pf ← mkFreshExprSyntheticOpaqueMVar stmt
    let (_, pg) ← pf.mvarId!.introN n
    let pt ← pg.getType
    let pg ← pg.withContext do pg.replaceTargetDefEq (← Core.betaReduce (pt.replaceFVar d.toExpr v))
    return (pf, pg)
  R.jpCache.modify (·.insert j pf)
  let saved ← getGoals
  setGoals [pg]
  let left ← ochainListR R
  R.parkedRef.modify (· ++ left)
  setGoals saved
  return pf

private meta partial def ohypTR (R : ORefs) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some x := runArgR? t | throwError "ohypR: not a run"
  let .fvar j := x.getAppFn | throwError "ohypR: not a join point"
  let pf ← jpLemmaR R t j
  let pfApp := mkAppN pf x.getAppArgs
  let pfTy ← inferType pfApp
  let pfFinal ← if pfTy.getAppArgs[1]!.isConstOf ``OTT && t.getAppArgs[1]!.isConstOf ``OEL0S
    then mkAppM ``origS_weaken_ET #[pfApp] else pure pfApp
  (← getMainGoal).assign pfFinal; replaceMainGoal []

private meta partial def ochainListR (R : ORefs) : TacticM (List MVarId) := do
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
      pure <| match runArgR? t with
        | some x => x.headBeta.getAppFn.isFVar
        | none => false
    let ok ← try
        if isJP then ohypTR R else evalTactic (← `(tactic| ochainR1))
        pure true
      catch _ => pure false
    if ok then work := (← getGoals) ++ work else left := left ++ [main]
  return left
end

elab "ochainR" : tactic => do
  let R : ORefs := ⟨← IO.mkRef {}, ← IO.mkRef []⟩
  let left0 ← ochainListR R
  let left := left0 ++ (← R.parkedRef.get)
  setGoals left

#o_mode_fn ArmFull.Functions.DBGDSCRint_read U

set_option maxHeartbeats 8000000 in
theorem GenX.ArmFull.Functions.AArch64_SysRegRead (op0 op1 crn crm op2 t : Int) :
    OrigS OEL0S OEL0S OTT (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t : M Unit) := by
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  refine origS_runSME_ni _ ?_ (by ni_direct) ors_TT
  ochainR
  all_goals exact EL0.liftE origSClosedTS _ (GenU.ArmFull.Functions.DBGDSCRint_read ())

#o_mode_fn ArmFull.Functions.execute_aarch64_instrs_system_register_system X
#o_mode_fn ArmFull.Functions.decode_msr_reg_aarch64_instrs_system_register_system X
#o_mode_fn ArmFull.Functions.decode_mrs_aarch64_instrs_system_register_system X

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
