/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.P.SveV1.Btt.Keep

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000

macro "#suffix_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.UserView.Btt.BttKeep
      IsaWitness.Std.UserView.Btt.BttAuto by btt_free)

#suffix_gen ArmFull.Functions.PMUEvent

namespace BP
theorem hint_Branch (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (Hint_Branch b) := by
  unfold Hint_Branch
  btt_free
end BP

theorem BttAuto.ArmFull.Functions.Hint_Branch (b : BranchType)
    (hb : b ≠ BranchType.BranchType_RESET) : BttKeep (Hint_Branch b) :=
  BP.hint_Branch b hb
end IsaWitness.Std.UserView.Btt
