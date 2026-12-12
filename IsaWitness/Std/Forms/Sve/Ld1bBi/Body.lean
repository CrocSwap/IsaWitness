/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, by have := x.pg.isLt; omega⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def address (offset : Int) (lanes : Nat) (b : BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt b (((offset *i lanes) +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (d : AccessDescriptor) (b : BitVec 64) : Prog :=
  load mask (zt x) p (address x.imm4.toInt p b) d data init

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (b : BitVec 64) : Prog :=
  Mem.accSVEProgV2 .MemOp_LOAD false true (x.rn.toNat != 31) fun d =>
    let run := transfer x mask init data d
    selectBase x.rn (Mask.anyActive mask 8) (run b) (.peek (base x.rn) run)

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6140 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6141 (.bits vl) fun init =>
        .choose 6142 (.bits 8) fun data => access x mask init data b

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti (SveAccess.checkSVE (finish x vl)))

end IsaWitness.Std.Forms.Sve.Ld1bBi
end
