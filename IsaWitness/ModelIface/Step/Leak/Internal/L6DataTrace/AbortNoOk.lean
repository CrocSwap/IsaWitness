/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Kit.Closure
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

/-- A successful single read cannot have taken the model's abort branch. -/
theorem abort_noOk [IsaWitness.ModelIface.Step.StepFacts] (va : BitVec 64) (f : FaultRecord) :
    ∀ s a t, AArch64_Abort va f s ≠ .ok a t := by
  change NoOk (AArch64_Abort va f)
  unfold AArch64_Abort
  repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
  | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)
  | unfold AArch64_VectorCatchException
  | unfold AArch64_BreakpointException
  | unfold AArch64_WatchpointException
  | unfold TakeGPCException
  | unfold AArch64_InstructionAbort
  | unfold AArch64_DataAbort

end IsaWitness.Std.Leak
