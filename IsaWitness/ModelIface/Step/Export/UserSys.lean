/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserSys
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef

public section
namespace IsaWitness.Export.UserSys
instance facts [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] :
      IsaWitness.ModelIface.Step.UserSys.Facts :=
  ⟨IsaWitness.ModelIface.Step.S3Undef.sys_take_pf⟩
end IsaWitness.Export.UserSys
