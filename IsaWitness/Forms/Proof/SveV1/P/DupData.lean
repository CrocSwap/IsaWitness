/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.P
public import IsaWitness.Forms.Sve.Table0
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Vector

@[expose] public noncomputable section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
open IsaWitness.Forms.Impl.SimdAccess IsaWitness.Forms.Impl.SimdLength
set_option autoImplicit false

def withVL (k : Nat → Prog) : Prog :=
  let next := Prog.peek (fun r => (lengthAt r).toNat) k
  testRegs streaming (lengthSetup true next) (lengthSetup false next)

def gate (bti : Bool) (next : Prog) : Prog :=
  testRegs Cntd.available next (EodCases.eodW bti Cntd.undef)

def writeZ {n : Nat} (i : Fin 32) (v : BitVec n) : Prog :=
  let store := SimdReg.storeWith i (fun _ => v) (fun _ => n)
  testRegs streaming (lengthSetup true store) (lengthSetup false store)

namespace Dup
open IsaWitness.Std.SveV1.Dup

def finish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) : Prog :=
  .bump 5406 <| .peek (operand rn) fun v =>
    .choose 5407 (.bits vl) fun init =>
      writeZ zd (Fill.fill (checkedLanes vl w) (fun _ => element w v) init)

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (SveAccess.checkSVE (finish (destination x) vl (width x) x.rn)))

def vectors : List Loc := (List.finRange 32).map Loc.z
def readSet : List Loc := Cntd.reads ++ vectors ++ (List.finRange 31).map Loc.gpr ++
  [.field .SP_EL0]
def writeSet : List Loc := vectors ++ [Loc.bInt .SEE]

def program : Program .dup where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1441 []
  reads := readSet
  writes := writeSet
  calls := Cntd.data.calls
  choices := [721, 137, 6, 5407, 514]
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end Dup
end IsaWitness.Forms.Impl.Forms.Sve
