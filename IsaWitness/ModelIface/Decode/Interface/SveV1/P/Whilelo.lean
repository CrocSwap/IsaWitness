/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Mask

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Whilelo

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  sf : BitVec 1
  rn : BitVec 5
  pd : BitVec 4

def encode (x : Fields) : BitVec 32 :=
  37#8 +++ x.size +++ 1#1 +++ x.rm +++ 0#3 +++ x.sf +++ 3#2 +++ x.rn +++ 0#1 +++ x.pd

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)
def rsize (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 32 x.sf.toNat)
def destination (x : Fields) : Fin 16 := ⟨x.pd.toNat, x.pd.isLt⟩

def operand (r : Nat) (idx : BitVec 5) (regs : Regs) : BitVec r :=
  if idx.toNat = 31 then 0 else BitVec.setWidth r ((regs.gpr[idx.toNat]?).getD 0)

def step {n r : Nat} (size : Nat) (rhs : BitVec r) (i : Nat)
    (acc : Bool × BitVec r × BitVec n) : Bool × BitVec r × BitVec n :=
  let (last, lhs, bits) := acc
  let active := last && ((lhs.toNat : Int) <b (rhs.toNat : Int))
  let bit := if active then 1#1 else 0#1
  (active, BitVec.addInt lhs 1, Fill.put i
    (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend bit size) : BitVec size) bits)

def generate {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n) : BitVec n :=
  ((List.range' 0 lanes).foldl (fun b i => step size rhs i b) (true, lhs, init)).2.2

open Mask

def findBit (test : Int → Option (BitVec 1)) (n : Nat) (rev : Bool)
    (fallback : BitVec 1) : BitVec 1 :=
  let d := direction n rev
  (scan test d.step n d.start).getD fallback

def select {p : Nat} (mask x : BitVec p) (w i : Int) : Option (BitVec 1) :=
  if atBit mask w i == 1#1 then some (atBit x w i) else none

def nonzero {p : Nat} (mask x : BitVec p) (w i : Int) : Option (BitVec 1) :=
  if (atBit mask w i == 1#1 && atBit x w i == 1#1) then some 0#1 else none

def flags {p : Nat} (mask x : BitVec p) (w : Int) : BitVec 4 :=
  let n := (fdiv_int (Sail.BitVec.length x) (fdiv_int w 8)).toNat
  let first := findBit (select mask x w) n false 0#1
  let zero := findBit (nonzero mask x w) n false 1#1
  let last := findBit (select mask x w) n true 0#1
  first +++ zero +++ (Complement.complement last) +++ 0#1

def maskFlags {p : Nat} (x : BitVec p) (w : Nat) :=
  flags (Sail.BitVec.castWidth (Ones (n := p))) x w

end IsaWitness.Std.SveV1.Whilelo
