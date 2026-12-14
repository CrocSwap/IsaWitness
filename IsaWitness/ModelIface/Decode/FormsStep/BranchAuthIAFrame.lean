/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.ModelIface.Decode.FormsStep.BranchAuthIAFrame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame.gcs_config_occ" in
source_success_projection_frame authIA_success_frame :
  (fun (ptr modifier : BitVec 64) (combined : Bool) => AuthIA ptr modifier combined)
    using IsaWitness.Std.Memory.callConfig

end IsaWitness.ModelIface.Decode.FormsStep.BranchAuthIAFrame
