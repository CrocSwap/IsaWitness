/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Debug.Off.QuietEdscrDefs
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off.QuietEdscr
set_option maxRecDepth 100000

section
set_option maxHeartbeats 8000000
source_projection_frame pmu_ed : fun (ev : BitVec 16) => PMUEvent ev using edOut
source_projection_frame spePre_ed : fun (u : Unit) => SPEPreExecution u using edOut
source_projection_frame pmu_off : fun (ev : BitVec 16) => PMUEvent ev using offOut
source_projection_frame pmu_mte : fun (ev : BitVec 16) => PMUEvent ev using mteOut
end

end IsaWitness.Std.Debug.Off.QuietEdscr
