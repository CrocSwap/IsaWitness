/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.SveV1.Btt.Spe5

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000

#prop_gen_slice ArmFull.Functions.SPEPostExecution
  IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto
  1200 1400 by btt_free

end IsaWitness.Std.UserView.Btt
