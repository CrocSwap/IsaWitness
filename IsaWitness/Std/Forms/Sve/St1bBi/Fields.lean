/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Decode.Binding.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.St1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

structure Fields where
  size : BitVec 2
  imm4 : BitVec 4
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  456#9 +++ x.size +++ 0#1 +++ x.imm4 +++ 7#3 +++ x.pg +++ x.rn +++ x.zt

def decodeBody (x : Fields) : SailM Unit :=
  decode_ST1B_Z_P_BI__ 0#2 x.size x.imm4 x.pg x.rn x.zt

end IsaWitness.Std.Forms.Sve.St1bBi
end
