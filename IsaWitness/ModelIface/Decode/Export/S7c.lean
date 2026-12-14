/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S7
public import IsaWitness.ModelIface.Decode.Defs.NonInventoryData
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Decode.Raise.Coverage

public section

/-! [X] (Release input) S7c, decoder coverage (`Cycle.Interface.S7.s7_decoder_coverage_stmt`),
proved by the private `ModelIface.Decode.Raise.Coverage` from Core's model facts, whose instances
Release takes from `Core.Export.ModelFacts`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S7c

variable [hEod : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [hVl : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [hBs : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [hRg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
include hEod hAe hVl hBs hRg

theorem decoderCoverage :
    @IsaWitness.Std.Cycle.s7_decoder_coverage_stmt
      IsaWitness.Std.Cycle.nonInventoryDataInst :=
  IsaWitness.ModelIface.Decode.Raise.s7_decoder_coverage

end IsaWitness.Export.S7c
