/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenanceFetchFrames
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenanceFetchFrames
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Creating an instruction fetch access descriptor keeps the current encoding mode. -/

public section
namespace IsaWitness.Std.Leak
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

source_success_projection_frame desc_mode : (CreateAccDescIFetch () : SailM AccessDescriptor) using fetchMode

end IsaWitness.Std.Leak
end
