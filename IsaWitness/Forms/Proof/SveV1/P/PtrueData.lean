/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.DupData
public import IsaWitness.Forms.Proof.SveV1.P.CntbData
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Predicate

@[expose] public noncomputable section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
open IsaWitness.Forms.Impl.SimdAccess IsaWitness.Forms.Impl.SimdLength
set_option autoImplicit false

open IsaWitness.Std.SveV1.Write

def storeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  .choose 514 .bool fun zero =>
    .setRegs (fun _ r => updateP i (predicateValue r._P[i] v zero) r) [.p i] .done

def writeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  testRegs streaming (lengthSetup true (storeP i v)) (lengthSetup false (storeP i v))

def predicates : List Loc := (List.finRange 16).map Loc.p

namespace Ptrue
open IsaWitness.Std.SveV1.Ptrue

def generate (pd : Fin 16) (n lanes size : Nat) (count : Int) : Prog :=
  .choose 5414 (.bits n) fun init => writeP pd (Fill.fill lanes (pbit size count) init)

def finish (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) : Prog :=
  let n := IsaWitness.Std.SveV1.Dup.checkedLanes vl 8
  let lanes := IsaWitness.Std.SveV1.Dup.checkedLanes vl width
  let size := IsaWitness.Std.SveV1.Dup.checkedLanes width 8
  let rest := Prog.bump 1743 (generate pd n lanes size (Cntb.elementsFor (Int.ediv vl width) pat))
  testRegs streaming (lengthSetup true rest) (lengthSetup false rest)

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (SveAccess.checkSVE (finish (destination x) vl (width x) x.pattern)))

def readSet : List Loc := Cntd.reads ++ predicates
def writeSet : List Loc := predicates ++ [Loc.bInt .SEE]

def program : Program .ptrue where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1456 []
  reads := readSet
  writes := writeSet
  calls := Cntd.data.calls
  choices := [721, 137, 6, 5414, 514]
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end Ptrue
end IsaWitness.Forms.Impl.Forms.Sve
