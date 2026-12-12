/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryCase
public import IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3LandScope
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.SimdStructure
variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem cycleA64Word_of_reachExec (H : S3Hyp inv s c acc)
    {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (reach : ReachExec s sF sX drawn w) : cycleA64Word s = some w := by
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, draw, pend, reset, pref, addr⟩, fetch, _⟩ := reach
  have hs0 := cycleDraws_state draw
  subst s0
  have ready := userReadyCycle_to_stepReady H.ready H.hnoReset
  have after := takePending_false_stepReady ready pend
  rw [resetCheck_notReset s1 after.btt] at reset
  cases reset
  obtain ⟨raw, path, rfl⟩ := reachesPending_of_cycleDraws ready.off draw
  have obs : cycleA64Word s = some w := by
    refine cycleA64Word_iff.mpr ⟨raw, s, s1, sF, path, pend,
      svcFetchRun_of_actual after.cycle.edesrZero pref ?_⟩
    simpa only [Bind.bind, EStateM.bind, addr] using fetch
  exact obs

/-- Observe the decoded target schedule at the very same cycle, after SyncEnd. -/
theorem StructureEntry.wordBound {real : Type} [SailReal real] (H : S3Hyp inv s c acc)
    (h : StructureEntry real inv s t) :
    ∃ w, cycleA64Word s = some w ∧
      (∃ prior i rest, structureTargets w = prior ++ i :: rest ∧
        LaneAgree prior (projRegs s) (projRegs t)) ∧
      (let rt := target (w.extractLsb' 0 5)
       if w.getLsbD 24 then LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2] (projRegs s) (projRegs t)
       else LaneAgree [rt, rotateRegister rt 1, rotateRegister rt 2, rotateRegister rt 3] (projRegs s) (projRegs t)) := by
  obtain ⟨_, _, f, x, dr, w, _, _, _, _, reach, _, _, _, _, _, same, fault⟩ := h
  refine ⟨w, cycleA64Word_of_reachExec H reach, ?_, ?_⟩
  · obtain ⟨pre, i, rest, eq, agree, _⟩ := fault
    exact ⟨pre, i, rest, eq, same.symm ▸ agree⟩
  · rw [same]
    exact fault.wordBound

end
end IsaWitness.Std.Cycle.Proof
