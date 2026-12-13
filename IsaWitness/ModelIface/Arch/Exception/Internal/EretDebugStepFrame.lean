/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Exception.Iesb

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

source_projection_frame eretDebugStep_rmte :
  (fun (spsr : BitVec 64) => DebugExceptionReturnSS spsr) using rmte
end
end IsaWitness.Std.Exception.Iesb
