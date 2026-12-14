/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.SveV1.Btt.Pmu

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
#suffix_gen ArmFull.Functions.AArch64_BranchAddr
#suffix_gen ArmFull.Functions.BRBEBranch
#suffix_gen ArmFull.Functions.HaveBRBExt
#suffix_gen ArmFull.Functions.HaveStatisticalProfiling
#suffix_gen ArmFull.Functions.SPEBranch
#suffix_gen ArmFull.Functions.UsingAArch32
#suffix_gen ArmFull.Functions.ZeroExtend1

namespace BP
set_option maxRecDepth 100000
theorem branchTo {k_N : Nat} (target : BitVec k_N) (b : BranchType) (c : Bool)
    (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchTo target b c) := by
  unfold BranchTo
  btt_free
end BP

theorem BttAuto.ArmFull.Functions.BranchTo {n : Nat} (target : BitVec n)
    (b : BranchType) (c : Bool) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchTo target b c) :=
  BP.branchTo target b c hb

end IsaWitness.Std.UserView.Btt
