/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

def alignCallKinds : List CallKind := [.spAlignmentFault, .alignmentAbort]

end IsaWitness.Cycle.Proof.User.Faults
