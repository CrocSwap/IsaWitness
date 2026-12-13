/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.WKeep

open Lean Elab Tactic Meta in
/-- Generalize a value-level `let` or beta-redex `(fun x => b) v` into `∀ x, P (b x)` without
substituting `v`, preventing record-update blowup while leaving program join points to `ev_jp`. -/
elab "ev_abs_let_beta" : tactic => withMainContext do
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
    if isProg then throwError "is program let (use ev_jp)"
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
/-- Like `write_keep_inst_tac`, abstracting value `let`s and beta-redexes first. -/
macro "write_keep_abs_tac " name:ident pfx:ident : tactic => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(tactic| repeat (first
    | ev_abs_let_beta
    | rl_heads $closed resolving wk_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        rw [$iff:ident]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | ev_known_inst $pfx
    | rl_prims $closed resolving wk_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

end IsaWitness.Std.Kit.Closure.WKeep
end
