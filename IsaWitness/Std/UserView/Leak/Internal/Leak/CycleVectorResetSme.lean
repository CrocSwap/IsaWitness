/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull
public import IsaWitness.Std.Kit.Core.SuccessFrame
import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey

/-! Successful SME reset preserves the state after erasing user register contents. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

private def zeroVectorView (s : IsaWitness.Std.State) : IsaWitness.Std.State :=
  {s with regs := userContentOf s.regs default}

source_success_projection_frame resetSME_public :
  (fun (u : Unit) => ResetSMEState u) using zeroVectorView
