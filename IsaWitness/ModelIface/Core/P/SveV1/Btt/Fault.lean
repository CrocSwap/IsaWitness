/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.SveV1.Btt.Branch

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
#suffix_gen ArmFull.Functions.AArch64_UndefinedFault
#suffix_gen ArmFull.Functions.UnallocatedA32_Instruction
#suffix_gen ArmFull.Functions.UnallocatedT32_16_Instruction
#suffix_gen ArmFull.Functions.UnallocatedT32_32_Instruction
#suffix_gen ArmFull.Functions.Unreachable

end IsaWitness.Std.UserView.Btt
