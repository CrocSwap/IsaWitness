/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.St1bBr.Fields
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Store
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.St1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def lanes (x : Fields) (vl : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv vl (width x))
def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, by have := x.pg.isLt; omega⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def offset (rm : BitVec 5) (r : Regs) : BitVec 64 :=
  if rm.toNat = 31 then 0 else (r.gpr[rm.toNat]?).getD 0

def address (v : BitVec 64 × BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt v.1 ((v.2.toNat +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (d : AccessDescriptor)
    (v : BitVec 64 × BitVec 64) (src : BitVec vl) : Prog :=
  store mask src (width x) (lanes x vl) (address v) d

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (b off : BitVec 64) : Prog :=
  Mem.accSVEProgV2 .MemOp_STORE false true true fun d =>
    selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask d (b,off) init)
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
        readSized (zValue (zt x) vl) (transfer x mask d (ptr,v)))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6550 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6551 (.bits 64) fun off =>
        .choose 6552 (.bits vl) fun init => access x mask init b off

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (if x.rm == 31#5 then undefinedBody else SveAccess.checkSVE (finish x vl)))

end IsaWitness.Std.Forms.Sve.St1bBr
end
