/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.P.Kit.AddSubImm.Core.Defs

@[expose] public noncomputable section

/-!
# ADD, ADDS, SUB, SUBS (shifted register): the family core

`execute_..._add_sub_shiftedreg d datasize m n setflags amount shift_type sub_op`, proved once for
every `S`, `op`:
* `execS64`, `execS32`: the execute (XZR/WZR reads and the discarded XZR write as `if`s, no case
split);
* the program: UNDEFINED (a `raise`) for `shift = 11` and for 32 bits with `imm6<5> = 1`, exactly
the decode's own
  guards, otherwise the execute's draws and one register update;
* its read footprint (`execSpec`), for `Kit/BtiStep`.
The decode has no draw (`ks = []`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regs IsaWitness.Std.Forms.AddSubImm
set_option autoImplicit false
namespace IsaWitness.Std.Forms.AddSubShift

/-! ## Execute -/

/-- Wn, WZR for 31. -/
@[expose] def rd32 (n : BitVec 5) (r : Regs) : BitVec 32 :=
  if n.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 ((r.gpr[n.toNat]?).getD 0)

/-- The register shift (`ROR` excluded: add/sub never decodes it). -/
@[expose] def shiftV {N : Nat} (st : ShiftType) (v : BitVec N) (amt : Nat) : BitVec N :=
  match st with
  | .ShiftType_LSL => v <<< ((amt : Nat) : Int)
  | .ShiftType_LSR => v >>> ((amt : Nat) : Int)
  | .ShiftType_ASR => BitVec.sshiftRight v (Sail.Int.toNatChecked ((amt : Nat) : Int))
  | .ShiftType_ROR => v


noncomputable def bump3s (s : State) : State := bumpState 3920 (bumpState 3919 (bumpState 3918 s))

/-- The decode's shift type. -/
@[expose] def decShift (sh : BitVec 2) : ShiftType :=
  if sh = 0#2 then .ShiftType_LSL else
      if sh = 1#2 then .ShiftType_LSR else if sh = 2#2 then .ShiftType_ASR
  else .ShiftType_ROR

/-! ## Fields and encoding -/


/-- The encoding, with the form's fixed bits 30..24 (`op`, `S`, `01011`) as `mid`; bit 21 is 0. -/
@[expose] def encodeG (mid : BitVec 7) (x : Fields) : BitVec 32 :=
  (((((((x.sf +++ mid) +++ x.shift) +++ (0#1 : BitVec 1)) +++ x.Rm) +++ x.imm6) +++ x.Rn) +++ x.Rd)

/-! ## Semantics -/


@[expose] def result (S op : Bool) (x : Fields) (r : Regs) : BitVec 64 × BitVec 4 :=
  if x.sf = 1#1 then
    let rr := AddWithCarry (rd64 x.Rn r) (opnd2 op (shiftV (decShift x.shift) (rd64 x.Rm r)
        x.imm6.toNat)) (cin op)
    (rr.1, rr.2)
  else
    let rr := AddWithCarry (rd32 x.Rn r) (opnd2 op (shiftV (decShift x.shift) (rd32 x.Rm r)
        x.imm6.toNat)) (cin op)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

@[expose] def writeResult (S op : Bool) (x : Fields) (r : Regs) : Regs :=
  writeX64 x.Rd (result S op x r).1 (if S then setNZCV (result S op x r).2 r else r)

@[expose] def resultFootprint (S : Bool) (x : Fields) : Footprint :=
  (if S then [.nzcv] else []) ++ (if h : x.Rd.toNat < 31 then [.gpr ⟨x.Rd.toNat, h⟩] else [])

/-- The model, from the end-of-decode check on: the decode's UNDEFINED guards, then the execute. -/
@[expose] noncomputable def execBody (S op : Bool) (x : Fields) : SailM Unit :=
  if bad x then sailThrow (.Error_Undefined ())
  else if x.sf = 1#1 then
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg x.Rd.toNat 64 x.Rm.toNat x.Rn.toNat
        S x.imm6.toNat
      (decShift x.shift) op
  else execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg x.Rd.toNat 32 x.Rm.toNat
         x.Rn.toNat S
      x.imm6.toNat (decShift x.shift) op

/-! ## Read footprint -/


end IsaWitness.Std.Forms.AddSubShift
