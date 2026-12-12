/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Fill.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def step {n r : Nat} (size : Nat) (rhs : BitVec r) (i : Nat)
    (acc : Bool × BitVec r × BitVec n) : Bool × BitVec r × BitVec n :=
  let (last, lhs, bits) := acc
  let active := last && ((lhs.toNat : Int) <b (rhs.toNat : Int))
  let bit := if active then 1#1 else 0#1
  (active, BitVec.addInt lhs 1, Fill.put i
    (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend bit size) : BitVec size) bits)

def generate {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n) : BitVec n :=
  ((List.range' 0 lanes).foldl (fun b i => step size rhs i b) (true, lhs, init)).2.2

noncomputable def modelLoop {n r : Nat} (lanes size : Nat) (lhs rhs : BitVec r) (init : BitVec n) :
    SailM (Bool × BitVec r × BitVec n) := do
  let mut acc := (true, lhs, init)
  for i in [0:lanes -i 1:1]i do
    let (last, a, bits) := acc
    acc ← do
      let _ ← undefined_bool_at (← occLabel 5233) ()
      let cond ← do
        let x ← asl_Int a true
        let y ← asl_Int rhs true
        pure (x <b y)
      let active := last && cond
      let bit := if active then 1#1 else 0#1
      let out ← Elem_set bits i size (Sail.BitVec.castWidth (Sail.BitVec.zeroExtend bit size))
      pure (active, BitVec.addInt a 1, out)
  pure acc

end IsaWitness.Std.Forms.Sve.Whilelo
end
