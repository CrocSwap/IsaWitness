module
-- Core.Tools [T] (D665): the tactic syntax of Core.P Model.Closure.WKeep.Defs, moved
-- verbatim, but with its Core.P lemma names fully qualified (as resolved at the Core.P site),
-- so they resolve to the ModelFacts shims where the tactic is used, without opens (no Core.P
-- import).
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Tools.ReadCongr.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.RL.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public meta import Lean

public section

namespace IsaWitness.Std.Kit.Closure.WKeep

set_option hygiene false in
/-- Register side conditions: a read agrees across the write, a write commutes with it. -/
macro "wk_reg" : tactic => `(tactic| first
  | (intro _ _ hw; obtain ⟨_, hw⟩ := hw; subst hw; reg_read_eq)
  | (intro _ _; reg_read_eq))

end IsaWitness.Std.Kit.Closure.WKeep
end
