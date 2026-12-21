/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.SeeScope

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.SeeScope
set_option autoImplicit false
set_option maxRecDepth 8192
variable [IsaWitness.ModelIface.Step.StepFacts]

#prop_gen ArmFull.Functions.CreateAccDescIFetch SeeKeep SeeAuto by
  write_keep_inst_tac SeeKeep SeeAuto

theorem ifetchAcc_See_impl (s : State) (v : Int) :
    ifetchAcc (W Register.SEE v s) = ifetchAcc s := by
  simpa only [ifetchAcc] using CycleAddress.runVal_write
    ((SeeKeep.iff _).1 (SeeAuto.ArmFull.Functions.CreateAccDescIFetch ())) v s

end IsaWitness.Std.UserView.SeeScope
