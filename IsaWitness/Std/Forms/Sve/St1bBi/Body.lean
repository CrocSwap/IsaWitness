/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBi.Fields
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Store
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.St1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def lanes (x : Fields) (vl : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv vl (width x))
def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, by have := x.pg.isLt; omega⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def address (offset : Int) (lanes : Nat) (b : BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt b (((offset *i lanes) +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (d : AccessDescriptor)
    (b : BitVec 64) (src : BitVec vl) : Prog :=
  store mask src (width x) (lanes x vl) (address x.imm4.toInt (lanes x vl) b) d

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (b : BitVec 64) : Prog :=
  Mem.accSVEProgV2 .MemOp_STORE false true (x.rn.toNat != 31) fun d =>
    selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask d b init)
      (.peek (base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask d ptr))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6698 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6699 (.bits vl) fun init => access x mask init b

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti (SveAccess.checkSVE (finish x vl)))

end IsaWitness.Std.Forms.Sve.St1bBi
end
