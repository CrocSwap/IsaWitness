/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Fields
public import IsaWitness.Std.Forms.Sve.Whilelo.Frame
public import IsaWitness.Std.Forms.Sve.Whilelo.Scan
public import IsaWitness.Std.Forms.Sve.Whilelo.Loop
public import IsaWitness.Std.Forms.Sve.Write.Store
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Whilelo.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open IsaWitness.Std.SveAccess

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def rsize (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 32 x.sf.toNat)
def destination (x : Fields) : Fin 16 := ⟨x.pd.toNat, x.pd.isLt⟩

def operand (r : Nat) (idx : BitVec 5) (regs : Regs) : BitVec r :=
  if idx.toNat = 31 then 0 else BitVec.setWidth r ((regs.gpr[idx.toNat]?).getD 0)

def commit {p : Nat} (pd : Fin 16) (w : Nat) (result : BitVec p) : Prog :=
  let nzcv := flags (Sail.BitVec.castWidth (Ones (n := p))) result w
  .setRegs (fun _ => AddSubImm.setNZCV nzcv) [.nzcv] (fun _ => flagsFrame nzcv)
    (Write.writeP pd result)

def finish (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) : Prog :=
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  .peek (operand r rn) fun lhs => .peek (operand r rm) fun rhs =>
    .choose 5232 (.bits p) fun init =>
      .skip (fun _ => List.replicate lanes 5233)
        (commit pd w (generate lanes size lhs rhs init))

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) (rsize x) x.rn x.rm)))

end IsaWitness.Std.Forms.Sve.Whilelo
end
