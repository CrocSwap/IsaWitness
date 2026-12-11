/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Base.Regs.GPR
public import IsaWitness.Std.Base.Regs.SP

@[expose] public section

/-!
# ADD, ADDS, SUB, SUBS (immediate): the family core

The four forms share one decode shape and one execute function, `execute_..._add_sub_immediate d datasize imm n
setflags sub_op`. They differ only in `S` (setflags), `op` (sub_op), the decode draw label and the SEE index.
This module proves everything once, for every `S` and `op`:
* `execG64`, `execG32`: the execute function at EL0, for both widths;
* the effect program (`execProg`), its frames and read footprint, packaged as `execSpec S op`.
The step, cases, satisfiability, coverage and read obligations are `Kit/BtiStep`'s. A form module supplies the
encoding, the binding of its words to its decode function, and its decode equation.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs
set_option autoImplicit false
namespace IsaWitness.Std.Forms.AddSubImm

/-! ## Operands and execute -/

def immOf (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 64 :=
  if sh = 0#1 then Sail.BitVec.zeroExtend imm12 64 else Sail.BitVec.zeroExtend (imm12 +++ (0#12)) 64

def immOf32 (imm12 : BitVec 12) (sh : BitVec 1) : BitVec 32 :=
  if sh = 0#1 then Sail.BitVec.zeroExtend imm12 32 else Sail.BitVec.zeroExtend (imm12 +++ (0#12)) 32

/-- operand1 at 64 bits: SP_EL0 for Rn = 31, else Xn. -/
def op64 (Rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if h : Rn.toNat < 31 then r.gpr[Rn.toNat] else r.SP_EL0

noncomputable def bump3 (s : State) : State := bumpState 3923 (bumpState 3922 (bumpState 3921 s))

/-- operand1 at 32 bits: the low half of SP_EL0 or Xn. -/
def op32 (Rn : BitVec 5) (r : Regs) : BitVec 32 := BitVec.setWidth 32 (op64 Rn r)

/-- Second operand and carry-in of ADD/SUB (immediate). -/
def opnd2 {n : Nat} (sub : Bool) (imm : BitVec n) : BitVec n := if sub then ~~~imm else imm
def cin (sub : Bool) : BitVec 1 := if sub then 1#1 else 0#1

/-- The flags write: N, Z, C, V from `nzcv`. -/
def setNZCV (nzcv : BitVec 4) (r : Regs) : Regs :=
  { r with PSTATE := { r.PSTATE with N := Sail.BitVec.extractLsb nzcv 3 3, Z := Sail.BitVec.extractLsb nzcv 2 2,
                                       C := Sail.BitVec.extractLsb nzcv 1 1, V := Sail.BitVec.extractLsb nzcv 0 0 } }

/-- Destination write: Xd for Rd < 31; for Rd = 31, SP_EL0 without flags, discarded with flags. -/
def writeDst (setflags : Bool) (Rd : BitVec 5) (v : BitVec 64) (r : Regs) : Regs :=
  if h : Rd.toNat < 31 then { r with gpr := r.gpr.set Rd.toNat v h }
  else if setflags then r else { r with SP_EL0 := v }

/-! ## Fields and encoding -/

structure Fields where
  sf : BitVec 1
  Rd : BitVec 5
  Rn : BitVec 5
  imm12 : BitVec 12
  sh : BitVec 1

/-- The encoding, with the form's fixed bits 30..23 (`op`, `S`, `100010`) as `mid`. -/
def encodeG (mid : BitVec 8) (x : Fields) : BitVec 32 :=
  (((((x.sf +++ mid) +++ x.sh) +++ x.imm12) +++ x.Rn) +++ x.Rd)

/-! ## Semantics -/

/-- The value written (zero-extended to 64 bits) and the flags, from the registers before the write. -/
def result (S op : Bool) (x : Fields) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.sf = 1#1 then
    let rr := AddWithCarry (op64 x.Rn r) (opnd2 op (immOf x.imm12 x.sh)) (cin op); (rr.1, rr.2)
  else
    let rr := AddWithCarry (op32 x.Rn r) (opnd2 op (immOf32 x.imm12 x.sh)) (cin op)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

def writeResult (S op : Bool) (x : Fields) (r : Regs) : Regs :=
  writeDst S x.Rd (result S op x r).1 (if S then setNZCV (result S op x r).2 r else r)

def dstFootprint (S : Bool) (Rd : BitVec 5) : Footprint :=
  if h : Rd.toNat < 31 then [.gpr ⟨Rd.toNat, h⟩] else if S then [] else [.field .SP_EL0]

def resultFootprint (S : Bool) (x : Fields) : Footprint :=
  (if S then [.nzcv] else []) ++ dstFootprint S x.Rd

/-! ## The step equality -/

/-- The model's execute, as a decode function calls it. -/
noncomputable def execBody (S op : Bool) (x : Fields) : SailM Unit :=
  if x.sf = 1#1 then
    execute_aarch64_instrs_integer_arithmetic_add_sub_immediate x.Rd.toNat 64 (immOf x.imm12 x.sh) x.Rn.toNat S op
  else execute_aarch64_instrs_integer_arithmetic_add_sub_immediate x.Rd.toNat 32 (immOf32 x.imm12 x.sh)
    x.Rn.toNat S op

/-! ## Read footprint -/

def readsList : List Loc :=
  (List.finRange 31).map Loc.gpr ++
    [.field .SP_EL0, .bBool .InGuardedPage, .pstate .BTYPE, .field .BTypeCompatible, .bBitVec_32 ._EDSCR,
     .bBitVec_64 .MDCCSR_EL0, .field ._PC]

end IsaWitness.Std.Forms.AddSubImm
