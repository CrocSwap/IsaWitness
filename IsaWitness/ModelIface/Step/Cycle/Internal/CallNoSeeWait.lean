/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSeeDisp
public import IsaWitness.ModelIface.Core.Tools.NoUser

/-!
# Calls never raise `Error_See`: hints and timed-wait roots (D989, split for C4 headroom)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser

namespace IsaWitness.ModelIface.Step.CallNoSee
set_option autoImplicit false

public section

source_no_user hints_noSee :
  fun x0 => execute_aarch64_instrs_system_hints x0 allowing NotSee
source_no_user hintWFE_noSee :
  fun x0 x1 => Hint_WFE x0 x1 allowing NotSee
source_no_user hintWFI_noSee :
  fun x0 x1 => Hint_WFI x0 x1 allowing NotSee

end
end IsaWitness.ModelIface.Step.CallNoSee
