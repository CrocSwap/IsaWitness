/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.WKeep

open Lean Elab Tactic Meta in
/-- Like `ev_known`, but synthesizes implicit/instance arguments (e.g. `[ForArch]`, `[Open]`). -/
elab "ev_known_inst " pfx:ident : tactic => withMainContext do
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

set_option hygiene false in
/-- Like `write_keep_tac`, using `ev_known_inst` so lemmas with instance arguments are reused. -/
macro "write_keep_inst_tac " name:ident pfx:ident : tactic => do
  let closed := Lean.mkIdent (name.getId ++ `closed)
  let iff := Lean.mkIdent (name.getId ++ `iff)
  `(tactic| repeat' (first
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
