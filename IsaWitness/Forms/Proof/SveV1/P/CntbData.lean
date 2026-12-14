/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.P
public import IsaWitness.Forms.Sve.Table0

@[expose] public noncomputable section
namespace IsaWitness.Forms.Impl.Forms.Sve.Cntb
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
set_option autoImplicit false

/-- CNTB and CNTD have identical variable fields. Only the fixed bits and scale differ. -/
abbrev Fields := Cntd.Fields

def encode (x : Fields) : BitVec 32 := 66#12 +++ x.imm4 +++ 56#6 +++ x.pattern +++ x.rd

def elementsFor (n : Int) (pattern : BitVec 5) : Int :=
  match pattern.toNat with
  | 11 => if n ≥ 64 then 64 else 0
  | 12 => if n ≥ 128 then 128 else 0
  | 13 => if n ≥ 256 then 256 else 0
  | _ => SveCount.elementsFor n pattern

def countValue (imm4 : BitVec 4) (pattern : BitVec 5) (r : Model.Regs) : BitVec 64 :=
  Model.integer_subrange
    (elementsFor (SimdLength.lengthAt r / 8) pattern * ((imm4.toNat : Int) + 1)) 63 0

def finish (imm4 : BitVec 4) (pattern rd : BitVec 5) : Prog :=
  let result := GprResult.prog [1743] rd (countValue imm4 pattern)
  SimdAccess.testRegs SimdAccess.streaming
    (SimdLength.lengthSetup true result) (SimdLength.lengthSetup false result)

def body (bti : Bool) (x : Fields) : Prog :=
  SimdAccess.testRegs Cntd.available
    (EodCases.eodW bti (SveAccess.checkSVE (finish x.imm4 x.pattern x.rd)))
    (EodCases.eodW bti Cntd.undef)

def program : Program .cntb where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1346 []
  reads := Cntd.reads
  writes := Cntd.data.writes
  calls := Cntd.data.calls
  choices := Cntd.data.choices
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end IsaWitness.Forms.Impl.Forms.Sve.Cntb
