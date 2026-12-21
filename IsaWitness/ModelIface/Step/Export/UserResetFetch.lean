/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Frame.Internal.UserResetFetch

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.SeeScope
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem ifetchAcc_See (s : State) (v : Int) :
    ifetchAcc (W Register.SEE v s) = ifetchAcc s :=
  ifetchAcc_See_impl s v

end IsaWitness.Std.UserView.SeeScope
