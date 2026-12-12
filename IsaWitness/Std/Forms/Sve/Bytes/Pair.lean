/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Load

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The generated load retains the final data temporary in the loop pair. -/
noncomputable def modelLoadPair {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    SailM Unit := do
  let (_, out) ← (do
    let mut b := (data, result)
    for i in [0:lanes -i 1:1]i do
      b ← modelLoadStep mask addr acc i b
    pure b : SailM (BitVec 8 × BitVec vl))
  Z_set zt.val vl (Sail.BitVec.castWidth out)

end IsaWitness.Std.Forms.Sve.Bytes
end
