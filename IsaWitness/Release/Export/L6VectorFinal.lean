/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6CheckedVectorShiftCompare
public import IsaWitness.Release.Export.L6CheckedVectorLoops

public section
namespace IsaWitness.Release.Export.L6Faults

/-- Shifts and comparisons use the same error ordering and exception argument
invariants as the dot products and reciprocal estimates. -/
theorem vectorFinal : CheckedFaults (formsVectorShiftCompare ++ formsVectorLoops) :=
  checkedVectorShiftCompare.append checkedVectorLoops

end IsaWitness.Release.Export.L6Faults
