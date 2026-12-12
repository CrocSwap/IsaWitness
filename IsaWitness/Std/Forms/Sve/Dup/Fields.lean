/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.Binding.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  zd : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  5#8 +++ x.size +++ 2062#12 +++ x.rn +++ x.zd

def decodeBody (x : Fields) : SailM Unit :=
  decode_DUP_Z_R__ x.size x.rn x.zd

end IsaWitness.Std.Forms.Sve.Dup
end
