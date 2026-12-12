/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Mask.Active
public import IsaWitness.Std.Forms.Sve.Bytes.Walk
public import IsaWitness.Std.Kit.RangeFold.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def lowByte {vl : Nat} (src : BitVec vl) (w : Nat) (i : Int) : BitVec 8 :=
  let v : BitVec w := Sail.BitVec.castWidth (Sail.BitVec.extractLsb src
    (Sail.Int.toNatChecked (((i *i w) +i w) -i 1)) (Sail.Int.toNatChecked (i *i w)))
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v 7 0)

def storeStep {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Nat) (_ : Unit) (k : Unit → Prog) : Prog :=
  if Mask.active mask w i then
    .call (fun _ => .mem (.write (addr i) 1 acc (lowByte src w i))) k
  else k ()

def store {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) : Prog :=
  walk (storeStep mask src w addr acc) (fun _ => .done) lanes 0 ()

noncomputable def modelStoreStep {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Int) (_ : Unit) : SailM Unit := do
  if ← ActivePredicateElement mask i w then
    let elem ← ((Sail.BitVec.castWidth) <$> Elem_read src i w : SailM (BitVec w))
    Mem_set (addr i) 1 acc (Sail.BitVec.castWidth (Sail.BitVec.extractLsb elem
      (Sail.Int.toNatChecked ((8 : Nat) -i 1)) 0))
  else pure ()

noncomputable def modelStore {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) : SailM Unit := do
  let mut v := ()
  for i in [0:lanes -i 1:1]i do
    v ← modelStoreStep mask src w addr acc i v
  pure v

end IsaWitness.Std.Forms.Sve.Bytes
end
