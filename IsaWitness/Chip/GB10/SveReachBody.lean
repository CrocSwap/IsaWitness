/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleUsable

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
public section
variable {real : Type} [SailReal real]

/-- The handler receives the original draw even though the decoder runs the fetched word. -/
@[expose] noncomputable def sve_decoded_body (drawn : __InstrEnc × BitVec 32) (w : BitVec 32) : SailM Unit := do
  sailTryCatch (do
    __DecodeExecute (real := real) .__A64 w
    PMUEvent PMU_EVENT_INST_RETIRED) (execHandler drawn.1 drawn.2)
  userEnd

theorem sve_reach_body {s sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s sF sX drawn w) :
    ∃ req s0 s1 s2, cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 ∧
      resetCheck s1 = .ok () s2 ∧
      (userBody (real := real) : SailM Unit) s2 = sve_decoded_body (real := real) drawn w sX := by
  obtain ⟨s4,⟨req,s0,s1,s2,s3,draws,pending,reset,preRun,addr⟩,fetch,mid⟩ := reach
  refine ⟨req,s0,s1,s2,draws,pending,reset,?_⟩
  simp only [userBody,sve_decoded_body,bind,EStateM.bind,preRun,sailTryCatch,
    PreSail.sailTryCatch,EStateM.tryCatch,addr,fetch,mid]

end
end IsaWitness.Chip.GB10
