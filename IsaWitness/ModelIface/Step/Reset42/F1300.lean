/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Frame.Internal.SeeScope
public import IsaWitness.ModelIface.Step.Reset42.F1200

public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.UserView.SeeScope
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable [IsaWitness.ModelIface.Step.StepFacts]
#prop_gen_slice ArmFull.Functions.__FetchInstr SeeKeep SeeAuto 1300 1400 by
  write_keep_inst_tac SeeKeep SeeAuto <;>
    first | exact SeeAuto.ArmFull.ConcurrencyInterfaceV1.sail_mem_read _
          | exact LocAlg.regmap_set_comm _ (by decide) _ _
          | exact (LocAlg.regmap_set_comm _ (by decide) _ _).symm
end IsaWitness.Std.UserView.SeeScope
