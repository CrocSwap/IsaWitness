module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.RL.Defs, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.RL

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- `pure x` closed by `C.pure` at the goal's OWN type argument (assigned without unification: after
a match in
a type has been compiled to `dite`/`Eq.rec`, `x`'s type and the goal's type argument are defeq but
the
elaborator's unifier can give up on them; the kernel checks the assignment). -/
elab "rl_pure " c:term:max : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let (_, p, isRun) ← goalProgram t
  if isRun then throwError "run form"
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  let cE ← Term.elabTerm c none
  let cTy ← whnf (← inferType cE)
  unless cTy.isAppOfArity ``ClosedRL 2 do throwError "not a ClosedRL proof"
  let pf := mkAppN (mkConst ``ClosedRL.pure) #[cTy.getArg! 0, cTy.getArg! 1, cE, p.getArg! 2,
              p.getArg! 3]
  g.assign pf
  replaceMainGoal []

set_option hygiene false in
/-- One head-directed step for the property whose closure proof is `C`. -/
syntax "rl_heads " term:max &" resolving " tactic : tactic

set_option hygiene false in
/-- Primitive fallbacks by definitional unfolding (Sail wrappers such as `ArmFull.readReg`). -/
syntax "rl_prims " term:max &" resolving " tactic : tactic

end IsaWitness.Std.Kit.Closure.RL
end
