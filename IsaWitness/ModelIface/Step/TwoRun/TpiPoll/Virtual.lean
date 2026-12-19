/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll.Queries

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.UserView.PollPub

@[expose] public section
namespace IsaWitness.ModelIface.Step.TwoRun.TpiPoll
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option maxRecDepth 24000

variable {V : List Loc}

/-- **Virtual**: two runs of `AArch64_PendingUnmaskedVirtualInterrupts` with any masks, from
states agreeing on `V ⊇ pollPubReads ∪ {EL, nRW}` with equal choice inputs, end agreeing on `V`
with equal `choiceState` and `choiceOcc` (values unrelated). -/
theorem virt_cpair (hV : ∀ l ∈ pollPubReads, l ∈ V) (hel : Loc.pstate .EL ∈ V)
    (hnrw : Loc.pstate .nRW ∈ V)
    (m₁ m₂ : BitVec 3) :
    CPair V (fun _ _ => True) (AArch64_PendingUnmaskedVirtualInterrupts m₁)
      (AArch64_PendingUnmaskedVirtualInterrupts m₂) := by
  unfold AArch64_PendingUnmaskedVirtualInterrupts
  cpair_walk hV hel hnrw

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
