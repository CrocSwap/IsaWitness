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

/-- **Physical**: as `virt_cpair`, for `AArch64_PendingUnmaskedPhysicalInterrupts`. The pending
sources (`__GIC_Pending` via `IRQPending`, the pure FIQ/SError sources) and the masks are data. -/
theorem phys_cpair (hV : ∀ l ∈ pollPubReads, l ∈ V) (hel : Loc.pstate .EL ∈ V)
    (hnrw : Loc.pstate .nRW ∈ V) (m₁ m₂ : BitVec 3) :
    CPair V (fun _ _ => True) (AArch64_PendingUnmaskedPhysicalInterrupts m₁)
      (AArch64_PendingUnmaskedPhysicalInterrupts m₂) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  cpair_walk hV hel hnrw

end IsaWitness.ModelIface.Step.TwoRun.TpiPoll
