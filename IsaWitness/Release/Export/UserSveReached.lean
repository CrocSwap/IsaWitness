/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSveReady
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle UserView
set_option autoImplicit false
attribute [local instance] stepSupplier

theorem reachedPc {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    x.regs._PC = s.regs._PC ∧ x.regs.__BranchTaken = false := by
  refine ⟨(reachedReady H reach).2, ?_⟩
  obtain ⟨_, _, _, mid⟩ := reach
  exact midNotBranched mid

end IsaWitness.Std.SveV1
