/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeTranslation
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
public import IsaWitness.ModelIface.Step.Shims

/-!
# `MemReadOk.NoSee`: SEE exclusion for `Mem_read` and `Mem_read__1`
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

#system_nonsee ArmFull.Functions.AArch64_MemSingle_read__1
#system_nonsee ArmFull.Functions.AArch64_MemSingle_read
#system_nonsee ArmFull.Functions.Mem_read__2
#system_nonsee ArmFull.Functions.Mem_read
#system_nonsee ArmFull.Functions.Mem_read__1

end
