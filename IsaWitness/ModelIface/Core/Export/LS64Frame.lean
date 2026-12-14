/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LS64Frame
import IsaWitness.ModelIface.Core.P.MemCallAcc.memLoad64B_readCfg

/-! # Core.Export.LS64Frame ([X]): instance of `ModelFacts.Add.LS64Frame.Facts`. -/
public section
namespace IsaWitness.Export.LS64Frame

instance : IsaWitness.ModelIface.ModelFacts.Add.LS64Frame.Facts where
  memLoad64B_readCfg := @IsaWitness.ModelIface.Core.P.MemCallAcc.memLoad64B_readCfg

end IsaWitness.Export.LS64Frame
