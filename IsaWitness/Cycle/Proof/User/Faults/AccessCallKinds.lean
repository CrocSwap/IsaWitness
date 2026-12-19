/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

def accessCallKinds : List CallKind :=
  [.barrier, .barrierExt, .query, .fpAccessTrap, .systemAccessTrap]

end IsaWitness.Cycle.Proof.User.Faults
