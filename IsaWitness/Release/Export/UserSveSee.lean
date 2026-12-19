/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.V.Walk

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model Cycle Cycle.Proof UserView
set_option autoImplicit false

theorem seeControls {s : State} {r : Regs} {see : Int}
    (inv : ExecInvW [] s s) (hr : r = Register.SEE.set see s.regs) :
    CycleSynchronousEntryConfig r ∧ KernelMaintainedCfg r :=
  by
    rw [hr]
    exact ⟨inv.1.1.2.1.1, seeKernel _ _ inv.1.1.2.2.1⟩

end IsaWitness.Std.SveV1
