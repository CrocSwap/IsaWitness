/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public section
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Standard simple call kinds handled by `SimpleErrorForm`. -/
def simpleErrorKinds : List CallKind :=
  [.branchTargetException, .barrier, .barrierExt, .query, .spAlignmentFault, .alignmentAbort,
   .fpAccessTrap, .systemAccessTrap]

end IsaWitness.Cycle.Proof.User.Faults
