/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame

theorem gcs_config_occ (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves IsaWitness.Std.Memory.callConfig
      (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame.gcs_config_occ" in
source_success_projection_frame addGcsConfigFrame :
  (fun (v : BitVec 64) => AddGCSRecord v) using IsaWitness.Std.Memory.callConfig

end IsaWitness.ModelIface.Decode.FormsStep.BranchGcsAddFrame
