/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Fetch.Internal.Fetch

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.Fetch
set_option autoImplicit false

theorem fetchProducer :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open],
      IsaWitness.Std.UserView.FetchProducer :=
  @_root_.IsaWitness.Std.UserView.StepInt.fetchProducer

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.Fetch
