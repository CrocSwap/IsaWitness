/- SPDX-License-Identifier: Apache-2.0 -/
module
namespace IsaWitness.Release.Observed.Address
set_option autoImplicit false
@[expose] public section

/-- The supplier establishes the case from the actual exception, stage,
    syndrome, implemented granule and address-tagging configuration.
    Invalid FAR cannot authorize the selection of a failing byte. -/
inductive Mode
  | exactByte
  | invalid
  | granule (lowBits : Fin 64)
  | unknownTopByte
  | unknownTopNibble
  | unknownBits59to56

def matchesFar (mode : Mode) (selected shown : BitVec 64) : Prop :=
  match mode with
  | .exactByte => selected = shown
  | .invalid => True
  | .granule n => selected.toNat >>> n.val = shown.toNat >>> n.val
  | .unknownTopByte => selected.extractLsb' 0 56 = shown.extractLsb' 0 56
  | .unknownTopNibble => selected.extractLsb' 0 60 = shown.extractLsb' 0 60
  | .unknownBits59to56 => selected.extractLsb' 0 56 = shown.extractLsb' 0 56 ∧
      selected.extractLsb' 60 4 = shown.extractLsb' 60 4

end
end IsaWitness.Release.Observed.Address
