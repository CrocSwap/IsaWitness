/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.CycleData

public section
namespace IsaWitness.Chip.Export.CycleFeatures
export IsaWitness.Chip.CycleData (
  aa64el0
  noAArch32Above
  ls64Dep
  noMteStoreOnly
  mte4PAuth2
)
end IsaWitness.Chip.Export.CycleFeatures
