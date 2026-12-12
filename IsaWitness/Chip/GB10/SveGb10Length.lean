/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Discharge
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdLengthQuery.Defs
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Kit.SimdLength

open ArmFull IsaWitness.Std IsaWitness.Chip
open IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Neither streaming mode nor a larger vector length is available on a matching GB10 core. -/
public theorem gb10_sve_length {r : Regs} (matched : MatchesChipFull gb10 r) :
    lengthAt r = 128 := by
  have off := featureAt_of_allCores (matchesChip_of_full matched) gb10_no_sme
  have norm : streaming r = false := by rw [streaming,off]; rfl
  unfold lengthAt lengthAtMode
  rw [norm,gb10_maximumNonStreamingVectorLength matched]
  simp only [Bool.false_eq_true,ite_false,roundedLength]
  repeat' first | split | omega
end IsaWitness.Chip.GB10
