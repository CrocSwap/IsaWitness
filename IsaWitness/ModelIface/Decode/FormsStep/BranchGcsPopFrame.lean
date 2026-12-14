/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame

@[expose] public noncomputable section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.ModelIface.Decode.FormsStep.BranchGcsPopFrame

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame.gcs_config_occ" in
source_success_projection_frame loadGcsConfigFrame :
  (fun (v : BitVec 64) (kind : GCSInstruction) => LoadCheckGCSRecord v kind) using
    IsaWitness.Std.Memory.callConfig

end IsaWitness.ModelIface.Decode.FormsStep.BranchGcsPopFrame
