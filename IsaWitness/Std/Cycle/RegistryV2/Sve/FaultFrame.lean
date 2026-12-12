/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Cycle.RegistryV2.Entry
public import IsaWitness.Std.Cycle.Proof.S3Exact.Defs

namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Only data writes in the declared effect bound are retained on this path.
Every decode updates SEE. -/
def faultFrame {k : Key model} (e : Entry k) : Footprint :=
  (e.program.writes.filter (fun l => decide (l ∈ s3DataLocs))).insert (.bInt .SEE)

def stageCalls : List CallKind :=
  [.branchTargetException, .fpAccessTrap, .takeException, .spAlignmentFault, .read, .write]

end
end IsaWitness.Std.RegistryV2.Sve
