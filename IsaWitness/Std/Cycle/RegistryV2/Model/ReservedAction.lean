/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0955

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

def reservedAction (w : BitVec 32) : SailM Unit := do
  writeReg Register.SEE 1017
  decode_udf_perm_undef_aarch64_instrs_udf (BitVec.slice w 0 16)

end
end IsaWitness.Std.Cycle.RegistryV2.Model
