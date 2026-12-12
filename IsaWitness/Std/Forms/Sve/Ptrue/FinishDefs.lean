/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Fill.Defs
public import IsaWitness.Std.Forms.Sve.Write.Store
public import IsaWitness.Std.Forms.Sve.Cntb.Elements
public import IsaWitness.Std.Forms.Sve.Ptrue.Fields
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

def pbit (size : Nat) (count i : Int) : BitVec size :=
  Sail.BitVec.castWidth (Sail.BitVec.zeroExtend (if (i <b count) then 1#1 else 0#1) size)

def generate (pd : Fin 16) (n lanes size : Nat) (count : Int) : Prog :=
  .choose 5414 (.bits n) fun init => Write.writeP pd (Fill.fill lanes (pbit size count) init)

def finish (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) : Prog :=
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let rest := Prog.bump 1743 (generate pd n lanes size (Cntb.elements (Int.ediv vl width) pat))
  testRegs streaming (lengthSetup true rest) (lengthSetup false rest)

end IsaWitness.Std.Forms.Sve.Ptrue
end
