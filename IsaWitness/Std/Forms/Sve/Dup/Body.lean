/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Fields
public import IsaWitness.Std.Forms.Sve.Fill.Defs
public import IsaWitness.Std.Forms.Sve.Write.Vector
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Dup.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def destination (x : Fields) : Fin 32 := ⟨x.zd.toNat, x.zd.isLt⟩

/-- Unlike a zero-register operand, register 31 in DUP selects SP. -/
def operand (rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if rn.toNat = 31 then r.SP_EL0 else (r.gpr[rn.toNat]?).getD 0

def element (w : Nat) (v : BitVec 64) : BitVec w :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v (Sail.Int.toNatChecked ((w -i 1))) 0)

def finish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) : Prog :=
  .bump 5406 <| .peek (operand rn) fun v =>
    .choose 5407 (.bits vl) fun init =>
      Write.writeZ zd (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w)) (fun _ => element w v) init)

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) x.rn)))

end IsaWitness.Std.Forms.Sve.Dup
end
