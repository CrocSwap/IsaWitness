/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.PtrueData
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo

@[expose] public noncomputable section
namespace IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std IsaWitness.Std.SveV1 IsaWitness.ModelIface
open IsaWitness.Forms.Impl.SimdAccess IsaWitness.Forms.Impl.SimdLength
set_option autoImplicit false

namespace Whilelo
open IsaWitness.Std.SveV1.Whilelo

def commit {p : Nat} (pd : Fin 16) (w : Nat) (result : BitVec p) : Prog :=
  .setRegs (fun _ => AddSubImm.setNZCV (maskFlags result w)) [.nzcv] (writeP pd result)

def finish (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) : Prog :=
  let p := IsaWitness.Std.SveV1.Dup.checkedLanes vl 8
  let lanes := IsaWitness.Std.SveV1.Dup.checkedLanes vl w
  let size := IsaWitness.Std.SveV1.Dup.checkedLanes w 8
  .peek (operand r rn) fun lhs => .peek (operand r rm) fun rhs =>
    .choose 5232 (.bits p) fun init =>
      .skip (fun _ => List.replicate lanes 5233)
        (commit pd w (generate lanes size lhs rhs init))

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (SveAccess.checkSVE (finish (destination x) vl (width x) (rsize x) x.rn x.rm)))

def readSet : List Loc := Cntd.reads ++ predicates ++ (List.finRange 31).map Loc.gpr
def writeSet : List Loc := predicates ++ [.nzcv, Loc.bInt .SEE]

def program : Program .whilelo where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1256 []
  reads := readSet
  writes := writeSet
  calls := Cntd.data.calls
  choices := [721, 137, 6, 5232, 514]
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end Whilelo
end IsaWitness.Forms.Impl.Forms.Sve
