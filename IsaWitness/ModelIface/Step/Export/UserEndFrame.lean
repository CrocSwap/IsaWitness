/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
import IsaWitness.ModelIface.Step.Cycle.Internal.UserEndFrame
public section
/-! [X] (D1746): exports `ModelIface.Step.UserEndFrame.Facts` (E1, the `userEnd` frame). -/
set_option autoImplicit false
namespace IsaWitness.Export.UserEndFrame
instance facts
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePost.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] :
    IsaWitness.ModelIface.Step.UserEndFrame.Facts where
  userEnd_agree := IsaWitness.Std.UserView.UserEndFrame.userEnd_agree_pf
end IsaWitness.Export.UserEndFrame
