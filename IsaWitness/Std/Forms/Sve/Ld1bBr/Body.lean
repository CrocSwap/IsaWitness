/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Fields
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, by have := x.pg.isLt; omega⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def offset (rm : BitVec 5) (r : Regs) : BitVec 64 :=
  if rm.toNat = 31 then 0 else (r.gpr[rm.toNat]?).getD 0

def address (v : BitVec 64 × BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt v.1 ((v.2.toNat +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (d : AccessDescriptor) (v : BitVec 64 × BitVec 64) : Prog :=
  load mask (zt x) p (address v) d data init

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (b off : BitVec 64) : Prog :=
  Mem.accSVEProgV2 .MemOp_LOAD false true true fun d =>
    let run := transfer x mask init data d
    selectBase x.rn (Mask.anyActive mask 8) (run (b, off))
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v => run (ptr, v))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 5923 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 5924 (.bits vl) fun init =>
        .choose 5925 (.bits 8) fun data =>
          .choose 5926 (.bits 64) fun off => access x mask init data b off

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (if x.rm == 31#5 then undefinedBody else SveAccess.checkSVE (finish x vl)))

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
