/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def fetchOff (ee : BitVec 1) (wa : AddressDescriptor) (acc : AccessDescriptor)
    (fault : FaultRecord) (n : Nat) (ti : TranslationInfo) : SailM (FaultRecord × BitVec n) := do
  ArmFull.assert (((n == 32) || (n == 64)) || (n == 128))
      "sail-inputs/03-v8_base.sail:19945.41-19945.42"
  let _ ← PreSail.occLabel 1244
  let _ ← PreSail.occLabel 1245
  let read ← PhysMemRead wa (Sail.Int.toNatChecked (Int.ediv n 8)) acc (some ti)
  let word : BitVec (8 * (n / 8)) := Sail.BitVec.castWidth read.2
  let value : BitVec n := Sail.BitVec.castWidth word
  pure (fault, if ee == 1#1 then reverse_endianness value else value)

def swapOff {n : Nat} (f : FaultRecord) (old new : BitVec n) (ee : BitVec 1)
    (acc : AccessDescriptor) (ad : AddressDescriptor) (ti : TranslationInfo) : SailM
        (FaultRecord × BitVec n) :=
      do
  let _ ← PreSail.occLabel 1406
  let _ ← PreSail.occLabel 1407
  let _ ← PreSail.occLabel 1408
  let _ ← PreSail.occLabel 1409
  let size := Sail.Int.toNatChecked (Int.ediv (Sail.BitVec.length old) 8)
  let pair ← PhysMemRead ad size acc (some ti)
  let raw : BitVec (8 * (n / 8)) := Sail.BitVec.castWidth pair.2
  let value : BitVec n := Sail.BitVec.castWidth raw
  let observed := if ee == 1#1 then reverse_endianness value else value
  if observed == old then
    let ordered := if ee == 1#1 then reverse_endianness new else new
    let _ ← PhysMemWrite ad size acc (some ti) (Sail.BitVec.castWidth ordered)
    pure (f, new)
  else
    pure (f, observed)

end
