/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.Binding.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

structure Fields where
  imm4 : BitVec 4
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  2624#12 +++ x.imm4 +++ 5#3 +++ x.pg +++ x.rn +++ x.zt

def decodeBody (x : Fields) : SailM Unit :=
  decode_LD1B_Z_P_BI_U8 0#4 x.imm4 x.pg x.rn x.zt

end IsaWitness.Std.Forms.Sve.Ld1bBi
end
