/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.LeakKey
public import IsaWitness.ModelIface.Step.Shims

noncomputable section
@[expose] public section

/-! Successful SVE reset preserves the state after erasing user register contents. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private def zeroVectorView (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  {s with regs := userContentOf s.regs default}

source_success_projection_frame resetSVE_public :
  (fun (u : Unit) => ResetSVEState u) using zeroVectorView

end
