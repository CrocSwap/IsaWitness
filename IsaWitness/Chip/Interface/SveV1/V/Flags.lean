/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Whilelo

/-- Both libc WHILELO sites compare 64-bit operands and produce a byte predicate. -/
def stageFlags (rn : BitVec 5) (r : Regs) : BitVec 4 :=
  let n := (SimdLength.lengthAt r).toNat / 8
  let lhs := operand 64 rn r
  let rhs := operand 64 2 r
  flags (Sail.BitVec.castWidth (Ones (n := n))) (generate n 1 lhs rhs (0 : BitVec n)) 8

end IsaWitness.Std.SveV1
