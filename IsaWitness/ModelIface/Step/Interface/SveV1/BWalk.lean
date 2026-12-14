/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BMask
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false

def walk {β : Type} (step : Nat → β → (β → Prog) → Prog) (finish : β → Prog) :
    Nat → Nat → β → Prog
  | 0, _, b => finish b
  | k+1, i, b => step i b (walk step finish k (i+1))

open SimdAccess SimdLength

def writeZ {n : Nat} (i : Fin 32) (v : BitVec n) : Prog :=
  let store := SimdReg.store i (fun _ => v) n
  testRegs streaming (lengthSetup true store) (lengthSetup false store)

def loadStep {p vl : Nat} (mask : BitVec p) (addr : Int → BitVec 64) (acc : AccessDescriptor)
    (i : Nat) (b : BitVec 8 × BitVec vl) (k : BitVec 8 × BitVec vl → Prog) : Prog :=
  if Mask.active mask 8 i then
    .call (fun _ => .mem (.read (addr i) 1 acc)) fun data =>
      k (data, Fill.put i data b.2)
  else k (b.1, Fill.put i 0#8 b.2)

def load {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8)
    (result : BitVec vl) : Prog :=
  walk (loadStep mask addr acc) (fun b => writeZ zt b.2) lanes 0 (data, result)

def lowByte {vl : Nat} (src : BitVec vl) (w : Nat) (i : Int) : BitVec 8 :=
  let v : BitVec w := Sail.BitVec.castWidth (Sail.BitVec.extractLsb src
    (Sail.Int.toNatChecked (((i *i w) +i w) -i 1)) (Sail.Int.toNatChecked (i *i w)))
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v 7 0)

def storeStep {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Nat) (_ : Unit)
    (k : Unit → Prog) : Prog :=
  if Mask.active mask w i then
    .call (fun _ => .mem (.write (addr i) 1 acc (lowByte src w i))) k
  else k ()

def store {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) : Prog :=
  walk (storeStep mask src w addr acc) (fun _ => .done) lanes 0 ()

end IsaWitness.Std.SveV1.Bytes
