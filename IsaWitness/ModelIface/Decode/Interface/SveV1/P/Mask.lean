/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Vector

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Mask

def direction (n : Nat) (rev : Bool) : IntRange :=
  if rev then {start := (n : Int) - 1, stop := 0, step := -1}
  else {start := 0, stop := (n : Int) - 1, step := 1}

def scan {α : Type} (test : Int → Option α) (stride : Int) : Nat → Int → Option α
  | 0, _ => none
  | k+1, i => match test i with
    | some b => some b
    | none => scan test stride k (i + stride)

def atBit {p : Nat} (x : BitVec p) (w i : Int) : BitVec 1 :=
  let off := i *i (Int.ediv (Sail.Int.toNatChecked w) 8)
  BitVec.setWidth 1 (BitVec.join1 [(BitVec.access x (Sail.Int.toNatChecked off))])

end IsaWitness.Std.SveV1.Mask
