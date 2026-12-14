/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BBase

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

open Bytes

namespace St1bBi

structure Fields where
  size : BitVec 2
  imm4 : BitVec 4
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  456#9 +++ x.size +++ 0#1 +++ x.imm4 +++ 7#3 +++ x.pg +++ x.rn +++ x.zt

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def lanes (x : Fields) (vl : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv vl (width x))
def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, Nat.lt_trans x.pg.isLt (of_decide_eq_true rfl)⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def address (offset : Int) (lanes : Nat) (b : BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt b (((offset *i lanes) +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (d : AccessDescriptor)
    (b : BitVec 64) (src : BitVec vl) : Prog :=
  store mask src (width x) (lanes x vl) (address x.imm4.toInt (lanes x vl) b) d

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (b : BitVec 64) : Prog :=
  accSVEProgV2 .MemOp_STORE false true (x.rn.toNat != 31) fun d =>
    selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask d b init)
      (.peek (base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask d ptr))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6698 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6699 (.bits vl) fun init => access x mask init b

def choices : List Nat := [721, 137, 6, 514, 769, 6698, 6699]

end St1bBi

namespace St1bBr

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  456#9 +++ x.size +++ x.rm +++ 2#3 +++ x.pg +++ x.rn +++ x.zt

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def lanes (x : Fields) (vl : Nat) : Nat := Sail.Int.toNatChecked (Int.ediv vl (width x))
def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, Nat.lt_trans x.pg.isLt (of_decide_eq_true rfl)⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def offset (rm : BitVec 5) (r : Regs) : BitVec 64 :=
  if rm.toNat = 31 then 0 else (r.gpr[rm.toNat]?).getD 0

def address (v : BitVec 64 × BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt v.1 ((v.2.toNat +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (d : AccessDescriptor)
    (v : BitVec 64 × BitVec 64) (src : BitVec vl) : Prog :=
  store mask src (width x) (lanes x vl) (address v) d

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl)
    (b off : BitVec 64) : Prog :=
  accSVEProgV2 .MemOp_STORE false true true fun d =>
    selectBase x.rn (Mask.anyActive mask (width x)) (transfer x mask d (b,off) init)
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
        readSized (zValue (zt x) vl) (transfer x mask d (ptr,v)))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6550 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6551 (.bits 64) fun off =>
        .choose 6552 (.bits vl) fun init => access x mask init b off

def choices : List Nat := [721, 137, 6, 514, 769, 6550, 6551, 6552]

end St1bBr

namespace Ld1bBi

structure Fields where
  imm4 : BitVec 4
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  2624#12 +++ x.imm4 +++ 5#3 +++ x.pg +++ x.rn +++ x.zt

def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, Nat.lt_trans x.pg.isLt (of_decide_eq_true rfl)⟩
def zt (x : Fields) : Fin 32 := ⟨x.zt.toNat, x.zt.isLt⟩

def address (offset : Int) (lanes : Nat) (b : BitVec 64) (i : Int) : BitVec 64 :=
  BitVec.addInt b (((offset *i lanes) +i i) *i (1 : Nat))

def transfer {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (d : AccessDescriptor) (b : BitVec 64) : Prog :=
  load mask (zt x) p (address x.imm4.toInt p b) d data init

def access {p vl : Nat} (x : Fields) (mask : BitVec p) (init : BitVec vl) (data : BitVec 8)
    (b : BitVec 64) : Prog :=
  accSVEProgV2 .MemOp_LOAD false true (x.rn.toNat != 31) fun d =>
    let run := transfer x mask init data d
    selectBase x.rn (Mask.anyActive mask 8) (run b) (.peek (base x.rn) run)

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 6140 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 6141 (.bits vl) fun init =>
        .choose 6142 (.bits 8) fun data => access x mask init data b

def choices : List Nat := [721, 137, 6, 514, 769, 6140, 6141, 6142]

end Ld1bBi

namespace Ld1bBr

structure Fields where
  rm : BitVec 5
  pg : BitVec 3
  rn : BitVec 5
  zt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  1312#11 +++ x.rm +++ 2#3 +++ x.pg +++ x.rn +++ x.zt

def pg (x : Fields) : Fin 16 := ⟨x.pg.toNat, Nat.lt_trans x.pg.isLt (of_decide_eq_true rfl)⟩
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
  accSVEProgV2 .MemOp_LOAD false true true fun d =>
    let run := transfer x mask init data d
    selectBase x.rn (Mask.anyActive mask 8) (run (b, off))
      (.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v => run (ptr, v))

def finish (x : Fields) (vl : Nat) : Prog :=
  .choose 5923 (.bits 64) fun b =>
    readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) fun mask =>
      .choose 5924 (.bits vl) fun init =>
        .choose 5925 (.bits 8) fun data =>
          .choose 5926 (.bits 64) fun off => access x mask init data b off

def choices : List Nat := [721, 137, 6, 514, 769, 5923, 5924, 5925, 5926]

end Ld1bBr

end IsaWitness.Std.SveV1
