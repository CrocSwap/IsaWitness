/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.Base
public meta import Lean

@[expose] public noncomputable section
open Lean Elab Command Tactic Meta
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.SysReg.Projected
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- Fast O(n) helper: extract `SimdAccess.el2At sX.regs = true` from local hypotheses
`(hb : P → SimdAccess.el2At sX.regs = true)` and `(h : P)`. -/
elab "sysreg_proj_el2_core" : tactic => withMainContext do
  let lctx ← getLCtx
  let goal ← getMainGoal
  let gty ← instantiateMVars (← goal.getType)
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if ty.isArrow then
      if ← isDefEq ty.bindingBody! gty then
        let dom := ty.bindingDomain!
        for d2 in lctx do
          if d2.isImplementationDetail then continue
          if ← isDefEq d2.type dom then
            goal.assign (mkApp decl.toExpr d2.toExpr)
            return
  throwTacticEx `sysreg_proj_el2_core goal m!"no matching el2At implication"

syntax "sysreg_proj_el2" : tactic
macro_rules
  | `(tactic| sysreg_proj_el2) => `(tactic| first
      | assumption
      | contradiction
      | sysreg_proj_el2_core
      | (try (simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
          Bool.false_or, Bool.or_false, beq_iff_eq] at *);
         all_goals (
           try contradiction;
           try (cases ‹_ = true ∧ _›);
           try (cases ‹_ = true ∧ _›);
           try (cases ‹_ ∧ _ = true›);
           try (cases ‹_ ∧ _ = true›);
           first | assumption | contradiction | sysreg_proj_el2_core)))

syntax "sysreg_proj_cond_true" : tactic
macro_rules
  | `(tactic| sysreg_proj_cond_true) => `(tactic|
      (try (simp only [EL0, EL1, EL2, EL3, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
        Bool.not_false, Bool.not_true, beq_iff_eq, bne_iff_ne, *]);
       all_goals decide))

syntax "sysreg_proj_cond_false" : tactic
macro_rules
  | `(tactic| sysreg_proj_cond_false) => `(tactic|
      (intro h_contra;
       try (simp only [EL0, EL1, EL2, EL3, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true,
        Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
        Bool.not_false, Bool.not_true, beq_iff_eq, bne_iff_ne, *] at h_contra);
       all_goals (first | contradiction | (cases h_contra) | omega)))

/-- Does `e` syntactically mention `ArmFull.Functions.EL2Enabled`? -/
private meta def hasEL2 (e : Expr) : Bool :=
  (e.find? fun sub => sub.isConstOf ``ArmFull.Functions.EL2Enabled).isSome

/-- Strip metadata, `let`, and `mdata` without unfolding definitions. -/
private meta partial def stripMeta (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => stripMeta b
  | .letE _ _ v b _ => stripMeta (b.instantiate1 v)
  | _ => pure e

/-- Extract the action `m` from `GT/G ... m`, `Ps ... m`, or `PsEL2 ... m`. -/
private meta def getAction (gty : Expr) : MetaM Expr := do
  let gty ← instantiateMVars gty
  stripMeta gty.appArg!

/-- Run a tactic syntax on the current main goal, returning `true` iff it closes it. -/
private meta def tryClose (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    evalTactic stx
    if (← getGoals).isEmpty then return true
    saved.restore; return false
  catch _ =>
    saved.restore; return false

/-- Linear O(N) prover for `Ps W sX m`. -/
private meta partial def solvePs : TacticM Unit := do
  let g ← getMainGoal
  let m ← g.withContext do getAction (← g.getType)
  if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| with_reducible exact ps_pure _))
  else if m.isAppOf ``readReg then
    evalTactic (← `(tactic| with_reducible exact ps_readReg _))
  else if m.isAppOf ``ArmFull.Functions.IsFeatureImplemented then
    evalTactic (← `(tactic| with_reducible exact ps_isFeatureImplemented _))
  else if m.isAppOf ``ArmFull.Functions.HaveEL then
    evalTactic (← `(tactic| with_reducible exact ps_haveEL _))
  else if m.isAppOf ``ArmFull.Functions.EL2Enabled then
    evalTactic (← `(tactic| with_reducible exact ps_el2Enabled))
  else if m.isAppOf ``ArmFull.Functions.EDSCR_read then
    evalTactic (← `(tactic| with_reducible exact ps_edscr_read))
  else if m.isAppOf ``ArmFull.Functions.Halted then
    evalTactic (← `(tactic| with_reducible exact ps_halted))
  else if m.isAppOf ``ArmFull.Functions.PhysicalCountInt then
    evalTactic (← `(tactic| with_reducible exact ps_physicalCountInt))
  else if m.isAppOf ``ArmFull.Functions.IsHighestEL then
    evalTactic (← `(tactic| with_reducible exact ps_isHighestEL _))
  else if m.isAppOf ``ArmFull.occLabel then
    evalTactic (← `(tactic| with_reducible exact ps_occLabel _))
  else if m.isAppOf ``ArmFull.undefined_int_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_int _))
  else if m.isAppOf ``ArmFull.undefined_bool_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_bool _))
  else if m.isAppOf ``ArmFull.undefined_bitvector_at then
    evalTactic (← `(tactic| with_reducible exact ps_undef_bv _ _))
  else if m.isAppOf ``ArmFull.Functions.__IMPDEF_boolean then
    evalTactic (← `(tactic| with_reducible exact ps_impdef_el3_sdd))
  else if m.isAppOf ``ArmFull.Functions.__UNKNOWN_bits then
    evalTactic (← `(tactic| with_reducible exact ps_unknown_bits _))
  else if m.isAppOf ``ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field then
    evalTactic (← `(tactic| with_reducible exact ps_get_selected_SPMACCESSR_EL1_field))
  else if m.isAppOf ``ArmFull.Functions.__get_FPCR then
    evalTactic (← `(tactic| with_reducible exact ps_get_FPCR _))
  else if m.isAppOf ``ArmFull.Functions.__ArmCertFpcrRead then
    evalTactic (← `(tactic| with_reducible exact ps_fpcrRead _))
  else if m.isAppOf ``ArmFull.Functions.AArch64_GetNumEventCountersAccessible then
    evalTactic (← `(tactic| with_reducible exact ps_getNumEventCountersAccessible))
  else if m.isAppOf ``ArmFull.Functions.X_read then
    evalTactic (← `(tactic| (with_reducible refine ps_xRead64 _ ?_); assumption))
  else if m.isAppOf ``ArmFull.Functions.IsG1ActivityMonitorImplemented then
    evalTactic (← `(tactic| (with_reducible refine ps_isG1ActivityMonitorImplemented _ ?_); omega))
  else if m.isAppOf ``Bind.bind then
    evalTactic (← `(tactic| with_reducible refine ps_bind ?_ fun _ => ?_))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePs
      setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePs
    | _ => throwError "solvePs: unexpected goals after ps_bind"
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| with_reducible refine ps_ite _ (fun _ => ?_) (fun _ => ?_)))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePs
      setGoals [g2]; solvePs
    | _ => throwError "solvePs: unexpected goals after ps_ite"
  else
    throwError m!"solvePs: unhandled action {m}"

/-- Linear O(N) prover for `PsEL2 W sX m` (only used when `hasEL2 m`!). -/
private meta partial def solvePsEL2 : TacticM Unit := do
  let g ← getMainGoal
  let m ← g.withContext do getAction (← g.getType)
  if m.isAppOf ``ArmFull.Functions.EL2Enabled then
    evalTactic (← `(tactic| with_reducible exact psEL2_el2Enabled))
  else if m.isAppOf ``Pure.pure then
    let val ← stripMeta m.appArg!
    if val.isConstOf ``Bool.false then
      evalTactic (← `(tactic| with_reducible exact psEL2_pure_false))
    else
      evalTactic (← `(tactic| with_reducible refine psEL2_pure_of ?_))
      evalTactic (← `(tactic| intro h_el2))
      evalTactic (← `(tactic|
        try (simp only [Bool.and_eq_true, Bool.false_and, Bool.and_false] at h_el2)))
      evalTactic (← `(tactic| all_goals (try contradiction)))
      evalTactic (← `(tactic| all_goals (try (cases h_el2))))
      evalTactic (← `(tactic| all_goals sysreg_proj_el2))
  else if m.isAppOf ``Bind.bind then
    let a ← stripMeta m.appFn!.appArg!
    if a.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_pure ?_))
      evalTactic (← `(tactic| try dsimp only)); solvePsEL2
    else if hasEL2 a then
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_el2 ?_ fun _ _ => ?_))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]; solvePsEL2
        setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePsEL2
      | _ => throwError "solvePsEL2: unexpected goals after psEL2_bind_el2"
    else
      evalTactic (← `(tactic| with_reducible refine psEL2_bind_ps ?_ fun _ => ?_))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]; solvePs
        setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solvePsEL2
      | _ => throwError "solvePsEL2: unexpected goals after psEL2_bind_ps"
  else if m.isAppOf ``ite then
    evalTactic (← `(tactic| with_reducible refine psEL2_ite _ (fun _ => ?_) (fun _ => ?_)))
    let gs ← getGoals
    match gs with
    | [g1, g2] =>
      setGoals [g1]; solvePsEL2
      setGoals [g2]; solvePsEL2
    | _ => throwError "solvePsEL2: unexpected goals after psEL2_ite"
  else
    -- If el2At sX.regs = true is already in scope, any Ps Bool is PsEL2.
    evalTactic (← `(tactic| with_reducible refine psEL2_of_el2 ?_ ?_))
    let [g1, g2] ← getGoals | throwError m!"solvePsEL2: unhandled action {m}"
    setGoals [g2]; evalTactic (← `(tactic| sysreg_proj_el2))
    if !(← getGoals).isEmpty then throwError m!"solvePsEL2: unhandled action {m}"
    setGoals [g1]; solvePs

/-- Linear syntactic stepper for `GT W sX E m`. Zero backtracking! -/
private meta partial def solveGT : TacticM Unit := do
  if (← getGoals).isEmpty then return
  if ← tryClose (← `(tactic| contradiction)) then return
  let g ← getMainGoal
  let m ← g.withContext do getAction (← g.getType)
  if m.isAppOf ``Pure.pure then
    evalTactic (← `(tactic| with_reducible exact g_pure_gt _))
  else if m.isAppOf ``sailThrow then
    if ← tryClose (← `(tactic| with_reducible exact g_throw_undef)) then return
    evalTactic (← `(tactic| with_reducible exact g_throw_unpred))
  else if m.isAppOf ``ArmFull.Functions.AArch64_SystemAccessTrap then
    let tgt ← stripMeta m.appFn!.appArg!
    if tgt.isConstOf ``ArmFull.Functions.EL1 then
      evalTactic (← `(tactic| (with_reducible refine g_trap1 ?_ _ ?_);
        (focus (assumption; done)); (focus (decide; done))))
    else if tgt.isConstOf ``ArmFull.Functions.EL2 then
      evalTactic (← `(tactic| (with_reducible refine g_trap2 ?_ ?_ _ ?_);
        (focus (assumption; done)); (focus (sysreg_proj_el2; done)); (focus (decide; done))))
    else if tgt.isConstOf ``ArmFull.Functions.EL3 then
      evalTactic (← `(tactic| (with_reducible refine g_trap3 ?_ _ ?_);
        (focus (assumption; done)); (focus (decide; done))))
    else
      throwError m!"solveGT: unhandled trap target {tgt}"
  else if m.isAppOf ``ArmFull.Functions.X_set then
    evalTactic (← `(tactic| (with_reducible refine g_xSet64 _ ?_ _); assumption))
  else if m.isAppOf ``ite then
    let saved ← saveState
    let posOk ← (try
      evalTactic (← `(tactic| with_reducible refine g_ite_pos ?_ ?_))
      let [gc, gt] ← getGoals | throwError "ite_pos"
      setGoals [gc]
      evalTactic (← `(tactic| sysreg_proj_cond_true))
      if !(← getGoals).isEmpty then throwError "cond_true incomplete"
      setGoals [gt]
      pure true
    catch _ => saved.restore; pure false)
    if posOk then solveGT; return
    let saved2 ← saveState
    let negOk ← (try
      evalTactic (← `(tactic| with_reducible refine g_ite_neg ?_ ?_))
      let [gc, gf] ← getGoals | throwError "ite_neg"
      setGoals [gc]
      evalTactic (← `(tactic| sysreg_proj_cond_false))
      if !(← getGoals).isEmpty then throwError "cond_false incomplete"
      setGoals [gf]
      pure true
    catch _ => saved2.restore; pure false)
    if negOk then solveGT; return
    evalTactic (← `(tactic| with_reducible refine g_iteH (fun _ => ?_) (fun _ => ?_)))
    let [g1, g2] ← getGoals | throwError "solveGT: unexpected goals after g_iteH"
    setGoals [g1]; solveGT
    setGoals [g2]; solveGT
  else if m.isAppOf ``Bind.bind then
    let a ← stripMeta m.appFn!.appArg!
    if a.isAppOf ``readReg then
      let reg ← stripMeta a.appArg!
      if reg.isConstOf ``ArmFull.Register.PSTATE then
        evalTactic (← `(tactic| with_reducible refine g_bind_readPSTATE _ fun _ _ => ?_))
        evalTactic (← `(tactic| try dsimp only)); solveGT
      else if reg.isConstOf ``ArmFull.Register.MDSCR_EL1 then
        evalTactic (← `(tactic| (with_reducible refine g_bind_readMDSCR ?_ _ fun _ _ => ?_);
          (focus (assumption; done))))
        evalTactic (← `(tactic| try dsimp only)); solveGT
      else if reg.isConstOf ``ArmFull.Register.PMUSERENR_EL0 then
        evalTactic (← `(tactic|
          (with_reducible refine g_bind_readPMUSERENR ?_ _ fun _ _ _ _ _ _ => ?_);
          (focus (assumption; done))))
        evalTactic (← `(tactic| try dsimp only)); solveGT
      else
        evalTactic (← `(tactic| with_reducible refine g_bind_ps (ps_readReg _) fun _ => ?_))
        evalTactic (← `(tactic| try dsimp only)); solveGT
    else if a.isAppOf ``ArmFull.Functions.Halted then
      evalTactic (← `(tactic| with_reducible refine g_bind_halted _ ?_))
      evalTactic (← `(tactic| try dsimp only)); solveGT
    else if a.isAppOf ``ArmFull.Functions.IsHighestEL then
      let saved ← saveState
      let ok ← (try
        evalTactic (← `(tactic| with_reducible refine g_bind_isHighestEL_el0 _ ?_ _ ?_))
        let [g1, g2] ← getGoals | throwError "ih"
        setGoals [g1]; evalTactic (← `(tactic| assumption))
        if !(← getGoals).isEmpty then throwError "ih"
        setGoals [g2]; pure true
      catch _ => saved.restore; pure false)
      if ok then evalTactic (← `(tactic| try dsimp only)); solveGT; return
      evalTactic (← `(tactic| with_reducible refine g_bind_ps (ps_isHighestEL _) fun _ => ?_))
      evalTactic (← `(tactic| try dsimp only)); solveGT
    else if a.isAppOf ``ArmFull.Functions.EL2Enabled then
      evalTactic (← `(tactic| with_reducible refine g_bind_el2Enabled_gt _ fun _ _ => ?_))
      evalTactic (← `(tactic| try dsimp only)); solveGT
    else if a.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| with_reducible refine g_bind_pure ?_))
      evalTactic (← `(tactic| try dsimp only)); solveGT
    else if hasEL2 a then
      let saved ← saveState
      let el2Ok ← (try
        evalTactic (← `(tactic| with_reducible refine g_bind_psEL2 ?_ fun _ _ => ?_))
        let [g1, g2] ← getGoals | throwError "psEL2"
        setGoals [g1]; solvePsEL2
        if !(← getGoals).isEmpty then throwError "psEL2 incomplete"
        setGoals [g2]
        pure true
      catch _ => saved.restore; pure false)
      if el2Ok then
        evalTactic (← `(tactic| try dsimp only)); solveGT; return
      -- Fallback to plain Ps if a mentions EL2Enabled in a negated/non-implying position
      evalTactic (← `(tactic| with_reducible refine g_bind_ps ?_ fun _ => ?_))
      let [g1, g2] ← getGoals | throwError "ps_fb"
      setGoals [g1]; solvePs
      setGoals [g2]; evalTactic (← `(tactic| try dsimp only)); solveGT
    else
      -- Try Ps first (covers 99% of compound pure binds in O(1)); fall back to bind_assoc/ite
      let saved ← saveState
      let psOk ← (try
        evalTactic (← `(tactic| with_reducible refine g_bind_ps ?_ fun _ => ?_))
        let [g1, g2] ← getGoals | throwError "ps"
        setGoals [g1]; solvePs
        if !(← getGoals).isEmpty then throwError "ps incomplete"
        setGoals [g2]
        pure true
      catch _ => saved.restore; pure false)
      if psOk then
        evalTactic (← `(tactic| try dsimp only)); solveGT; return
      if a.isAppOf ``Bind.bind then
        evalTactic (← `(tactic| with_reducible refine g_bind_assoc ?_))
        evalTactic (← `(tactic| try dsimp only)); solveGT
      else if a.isAppOf ``ite then
        evalTactic (← `(tactic| with_reducible refine g_bind_ite _ (fun _ => ?_) (fun _ => ?_)))
        let [g1, g2] ← getGoals | throwError "bind_ite"
        setGoals [g1]; solveGT
        setGoals [g2]; solveGT
      else
        throwError m!"solveGT: unhandled bind LHS {a}"
  else
    throwError m!"solveGT: unhandled action {m}"

elab "sysreg_proj_gt" : tactic => solveGT

/-- Batch command emitting `<handler>_gt` for an AutoGen SysReg handler. -/
elab "#sysreg_proj_gt " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_gt"))
  elabCommand (← `(command|
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 400000 in
    theorem $name {W : IsaWitness.Std.Footprint} {sX : IsaWitness.Std.State}
        {E : IsaWitness.Std.State → Prop}
        (ctx : IsaWitness.ModelIface.Step.SysReg.Projected.SysRegCtx W sX E)
        (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
        (ht : 0 ≤ t ∧ t ≤ 31) :
        IsaWitness.ModelIface.Step.SysReg.Projected.GT W sX E
          ($handler el op0 op1 crn op2 crm t) := by
      unfold $handler
      sysreg_proj_gt))

end IsaWitness.ModelIface.Step.SysReg.Projected
