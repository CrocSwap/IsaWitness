/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public noncomputable section
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- Guard predicate for any EL0 cache-by-VA key `(1, 3, 7, 1, crm)`. -/
def cacheVaGuard (target : BitVec 4) (op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) : Bool :=
  ((((crm == target) && (crn == 0b0111#4)) && (op0 == 0b01#2)) &&
    (op1 == 0b011#3)) && (op2 == 0b001#3)

end IsaWitness.Std.Cycle.Proof
