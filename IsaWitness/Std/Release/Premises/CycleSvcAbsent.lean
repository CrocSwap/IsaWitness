module
public import IsaWitness.Std.Release.Boundary.Defs
public import IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

theorem cycleSvcWord_interrupt {s p t : State} {req : InterruptReq}
    (draw : cycleDraws s = .ok req p) (taken : TakePendingInterrupts req p = .ok true t) :
    Boundary.cycleSvcWord s = none := by
  unfold Boundary.cycleSvcWord
  cases e : cycleA64Word s with
  | none => rfl
  | some w =>
    obtain ⟨_, _, _, _, h, no, _⟩ := cycleA64Word_iff.mp e
    cases draw.symm.trans (cycleDraws_of_reachesPending h)
    cases taken.symm.trans no

variable {s x : State} {drawn : __InstrEnc × BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1) (btt : BttNotReset s.regs) (reach : ReachFetch s x drawn)
include a64 btt reach

theorem cycleA64Word_fetch {w : BitVec 32} (observed : cycleA64Word s = some w) :
    ∃ t, __FetchInstr s.regs._PC x = .ok (.__A64, w) t := by
  obtain ⟨req, p, checked, f, h, no, fetched⟩ := cycleA64Word_iff.mp observed
  obtain ⟨_, _, _, _, _, draw, pend, reset, pref, addr⟩ := reach
  cases draw.symm.trans (cycleDraws_of_reachesPending h)
  cases pend.symm.trans no
  have same := (takePending_false_same (by rw [cycleDraws_state draw]; exact a64) pend).1
  have nr := Cycle.Proof.resetCheck_notReset _ (by rw [same, cycleDraws_state draw]; exact btt)
  cases reset.symm.trans nr
  obtain ⟨_, _, pre, fetchEq⟩ := svcFetchRun_some fetched
  cases pref.symm.trans pre
  refine ⟨f, ?_⟩
  simpa only [bind, EStateM.bind, addr] using fetchEq

theorem cycleSvcWord_fetch_error {e : Sail.Error exception} {t : State}
    (err : __FetchInstr s.regs._PC x = .error e t) :
    Boundary.cycleSvcWord s = none := by
  unfold Boundary.cycleSvcWord
  cases h : cycleA64Word s with
  | none => rfl
  | some w =>
    obtain ⟨_, ok⟩ := cycleA64Word_fetch a64 btt reach h
    cases err.symm.trans ok

end
end IsaWitness.Std.Release
