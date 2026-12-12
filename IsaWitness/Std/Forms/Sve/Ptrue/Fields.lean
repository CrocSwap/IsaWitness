/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.Binding.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

structure Fields where
  size : BitVec 2
  pattern : BitVec 5
  pd : BitVec 4

def encode (x : Fields) : BitVec 32 :=
  37#8 +++ x.size +++ 1592#12 +++ x.pattern +++ 0#1 +++ x.pd

def decodeBody (x : Fields) : SailM Unit :=
  decode_PTRUE_P_S__ x.size 0#1 x.pattern x.pd

end IsaWitness.Std.Forms.Sve.Ptrue
end
