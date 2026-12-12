/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.SveAccess.Reads
public import IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
public import IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Kit.SimdVectorStore
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.GprResult

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SveAccess
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

structure Fields where
  imm4 : BitVec 4
  pattern : BitVec 5
  rd : BitVec 5

def encode (x : Fields) : BitVec 32 := 66#12 +++ x.imm4 +++ 56#6 +++ x.pattern +++ x.rd

def available (r : Regs) : Bool := featureAt r .FEAT_SVE || featureAt r .FEAT_SME

def undef : Prog := .raise (fun _ => .Error_Undefined ())

def body (bti : Bool) (x : Fields) : Prog :=
  testRegs available (EodCases.eodW bti (checkSVE (finish x.imm4 x.pattern x.rd))) (EodCases.eodW bti undef)

def reads : List Loc := BtiStep.btiReads ++ accessReads ++ SimdReg.lengthReads

def execBody (x : Fields) : SailM Unit :=
  execute_CNTB_R_S__ (Sail.Int.toNatChecked (x.rd.toNat : Int)) 8
    (Sail.Int.toNatChecked ((x.imm4.toNat : Int) +i 1)) x.pattern

end IsaWitness.Std.Forms.Sve.Cntb
end
