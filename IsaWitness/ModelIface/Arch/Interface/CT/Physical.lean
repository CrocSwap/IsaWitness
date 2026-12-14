/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.CT
set_option autoImplicit false

/-- The memory request event at a physical read, including VA and access class. -/
def physicalEvent (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor) : Event :=
  .memRead ad.paddress.address.toNat n (some ad.vaddress.toNat)
    (AccessDescriptor_to_Access_kind acc) false

/-- Exact raw read after translation, uniform in the translation metadata. -/
def Physical (s : State) (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (v : BitVec (8 * n)) : Prop :=
  ∀ ti, PhysMemRead ad n acc ti s = .ok (CreatePhysMemRetStatus .Fault_None, v)
    { s with events := s.events.push (physicalEvent ad n acc) }

end IsaWitness.Std.CT
