/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.GB10

@[expose] public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Physical processor indices in the typed chip profile. -/
def cpuIds := List.range gb10.peCount

/-- The physical ID is read from the chip profile, before any kernel filtering. -/
def physicalMidr (pe : Nat) : Option (BitVec 64) :=
  (idRegister pe .midr).map (·.value)

def midrA725 := (physicalMidr 0).get rfl
def midrX925 := (physicalMidr 5).get rfl

/-- Register readouts as seen by EL0. An OS instance supplies the values.
These may be sanitized and imply no equality with physical register contents. -/
structure El0Profile where
  ctr : BitVec 64
  dczid : BitVec 64
  cntfrq : BitVec 64

end IsaWitness.Chip.GB10
end
