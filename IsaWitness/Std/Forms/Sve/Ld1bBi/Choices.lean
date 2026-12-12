/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Footprint

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

def choices : List Nat := [721, 137, 6, 514, 769, 6140, 6141, 6142]

end IsaWitness.Std.Forms.Sve.Ld1bBi
end
