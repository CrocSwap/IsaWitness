/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveObservedReach
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false

/-- The word at execution entry coincides with the source-cycle observation. -/
theorem sve_reach_observed {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w) :
    cycleA64Word s = some w := by
  obtain ⟨s4,⟨req,s0,s1,s2,s3,draw,poll,reset,hpre,addr⟩,fetch,_⟩ := reach
  obtain ⟨orig,request,rfl⟩ := reachesPending_of_cycleDraws H.ready.cfg.debugOff draw
  refine cycleA64Word_iff.mpr ⟨orig,s0,s1,sF,request,poll,?_⟩
  have step : StepReady s0 := by
    rw [cycleDraws_state draw]
    exact userReadyCycle_to_stepReady H.ready H.hnoReset
  have next := takePending_false_stepReady step poll
  rw [resetCheck_notReset s1 next.btt] at reset
  cases reset
  apply svcFetchRun_of_actual next.cycle.edesrZero hpre
  simpa only [bind,EStateM.bind,addr] using fetch

theorem sve_observed_iff {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (w : BitVec 32) :
    cycleA64Word s = some w ↔ ∃ drawn sF sX, ReachExec s sF sX drawn w := by
  exact ⟨sve_observed_reach H,fun ⟨_,_,_,reach⟩ => sve_reach_observed H reach⟩

end IsaWitness.Chip.GB10
end
