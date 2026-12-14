/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Forms.Proof.SveV1.P.Inventory
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDFPReads.Defs

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false

open IsaWitness.Std.SveV1 IsaWitness.ModelIface
namespace ByteAccessData
def reads : List Loc := LdstKit.vectorMemoryReads ++ (List.finRange 16).map Loc.p
def loadWrites : List Loc := (List.finRange 32).map Loc.z ++ [Loc.bInt .SEE]
def storeWrites : List Loc := [Loc.bInt .SEE]
def calls (load : Bool) : List CallKind :=
  [.branchTargetException, .fpAccessTrap, .takeException, .spAlignmentFault,
    if load then .read else .write]

end ByteAccessData

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti (SveAccess.checkSVE (finish x vl)))

def program : Program .st1bBi where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 2148 []
  reads := ByteAccessData.reads
  writes := ByteAccessData.storeWrites
  calls := ByteAccessData.calls false
  choices := choices
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end St1bBi

namespace St1bBr
open IsaWitness.Std.SveV1.St1bBr

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (if x.rm == 31#5 then Cntd.undef else SveAccess.checkSVE (finish x vl)))

def program : Program .st1bBr where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 2095 []
  reads := ByteAccessData.reads
  writes := ByteAccessData.storeWrites
  calls := ByteAccessData.calls false
  choices := choices
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end St1bBr

namespace Ld1bBi
open IsaWitness.Std.SveV1.Ld1bBi

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti (SveAccess.checkSVE (finish x vl)))

def program : Program .ld1bBi where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1960 []
  reads := ByteAccessData.reads
  writes := ByteAccessData.loadWrites
  calls := ByteAccessData.calls true
  choices := choices
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end Ld1bBi

namespace Ld1bBr
open IsaWitness.Std.SveV1.Ld1bBr

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (if x.rm == 31#5 then Cntd.undef else SveAccess.checkSVE (finish x vl)))

def program : Program .ld1bBr where
  Fields := Fields
  encode := encode
  cases := EodCases.cases body 1899 []
  reads := ByteAccessData.reads
  writes := ByteAccessData.loadWrites
  calls := ByteAccessData.calls true
  choices := choices
  raises := true
  raiseKinds := Cntd.data.raiseKinds
  invisible := []

end Ld1bBr

def bytePrograms : BytePrograms where
  ldBr := Ld1bBr.program
  ldBi := Ld1bBi.program
  stBr := St1bBr.program
  stBi := St1bBi.program

end IsaWitness.Forms.Impl.Forms.Sve

namespace IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
structure Effects (ld : Bool) (ks : List Nat) (p : Prog) : Prop where
  writes : p.Writes (if ld then loadWrites else storeWrites)
  callsOk : p.Calls (calls ld)
  choices : p.ChoiceSites ks
  kinds : p.Raises Cntd.data.raiseKinds
  draws : p.DrawsSafe
end IsaWitness.Forms.Impl.Forms.Sve.ByteAccessData
