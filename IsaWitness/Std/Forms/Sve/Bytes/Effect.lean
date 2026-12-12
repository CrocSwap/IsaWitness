/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def effects (load : Bool) (choices : List Nat) (p : Prog) : Prop :=
  p.Writes (if load then loadWrites else storeWrites) ∧
    p.Calls (calls load) ∧ p.ChoiceSites choices

end IsaWitness.Std.Forms.Sve.Bytes
end
