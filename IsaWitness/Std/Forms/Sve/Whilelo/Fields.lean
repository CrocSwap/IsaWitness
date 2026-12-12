/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.Binding.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  sf : BitVec 1
  rn : BitVec 5
  pd : BitVec 4

def encode (x : Fields) : BitVec 32 :=
  37#8 +++ x.size +++ 1#1 +++ x.rm +++ 0#3 +++ x.sf +++ 3#2 +++ x.rn +++ 0#1 +++ x.pd

def decodeBody (x : Fields) : SailM Unit :=
  decode_WHILELO_P_P_RR__ x.size x.rm x.sf 1#1 1#1 x.rn 0#1 x.pd

end IsaWitness.Std.Forms.Sve.Whilelo
end
