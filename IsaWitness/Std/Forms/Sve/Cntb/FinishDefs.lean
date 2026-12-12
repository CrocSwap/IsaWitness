/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntb.Elements
public import IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.Model.Regime

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

def countValue (imm4 : BitVec 4) (pattern : BitVec 5) (r : Regs) : BitVec 64 :=
  integer_subrange (elements (lengthAt r / 8) pattern *i (imm4.toNat + 1)) 63 0

def finish (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  let result := GprResult.prog [1743] rd (countValue imm4 pattern)
  testRegs streaming (lengthSetup true result) (lengthSetup false result)

end IsaWitness.Std.Forms.Sve.Cntb
end
