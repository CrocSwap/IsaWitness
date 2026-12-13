/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.CS

open Lean Elab Tactic Meta in
/-- Like `ev_known`, synthesizing implicit/instance arguments (e.g. `[ForArch]`). -/
elab "cs_known_inst " pfx:ident : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, _) ← IsaWitness.Std.Kit.Closure.goalProgram t
  let f := p.getAppFn
  let some n := f.constName? | throwError "no head"
  let lem := pfx.getId.eraseMacroScopes ++ n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let pf ← mkAppM lem p.getAppArgs
  unless ← isDefEq (← inferType pf) t do throwError "lemma type mismatch for {n}"
  g.assign pf
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- Generalize value-level `let`s and beta-redexes without substituting records. -/
elab "cs_abs_let_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (p0, p, isRun) ← IsaWitness.Std.Kit.Closure.goalProgram t
  let goalOf (e : Expr) : Expr :=
    let p0_ := if isRun then mkAppN p0.getAppFn (p0.getAppArgs.pop.push e) else e
    mkAppN t.getAppFn (t.getAppArgs.pop.push p0_)
  match p with
  | .letE nm ty v b _ =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program let"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | .app (.lam nm ty b _) v =>
    let isProg ← forallTelescope ty fun _ r => do
      let pt ← inferType p
      isDefEq r pt
    if isProg then throwError "is program beta"
    let g1ty ← withLocalDeclD nm ty fun x => mkForallFVars #[x] (goalOf (b.instantiate1 x))
    let g1 ← mkFreshExprSyntheticOpaqueMVar g1ty
    g.assign (mkApp g1 v)
    let (_, g1_) ← g1.mvarId!.intro1
    replaceMainGoal [g1_]
  | _ => throwError "not value let or beta"

set_option hygiene false in
/-- Like `cs_free`, using `cs_abs_let_beta` and `cs_known_inst`. -/
macro "cs_free_abs" : tactic => `(tactic| repeat' (first
  | cs_abs_let_beta
  | cs_heads IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact
       IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | (ev_head ArmFull.writeReg; exact IsaWitness.Std.Kit.Closure.CS.writeRegK _ _)
  | cs_known_inst IsaWitness.Std.Kit.Closure.CS.CsAuto
  | cs_prims IsaWitness.Std.Kit.Closure.CS.csClosed
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

set_option hygiene false in
/-- Like `#cs_gen_stage`, using `cs_free_abs`. -/
macro "#cs_gen_stage_abs " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.Kit.Closure.CS.CsKeep IsaWitness.Std.Kit.Closure.CS.CsAuto
      $small $big $stage $part by cs_free_abs)

end IsaWitness.Std.Kit.Closure.CS
end
