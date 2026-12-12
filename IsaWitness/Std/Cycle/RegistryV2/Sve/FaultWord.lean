/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultCase
public import IsaWitness.Std.Cycle.Outcome
import IsaWitness.Std.Cycle.Proof.S3PartTakenBridge
import all IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

/-- For the admitted word, every error of the full decoder is an allowed
architectural exit. The result refers to the very same state as Sail. -/
public theorem registered_failure (q : Query) {s t : State}
    (ready : ∀ p ∈ patterns, p.active q.word q.floor → Ready p.descriptor s)
    (start : ExecInv s s) (hB : DataMemoryBacked s) (hM : Mem.Store.MemPremises s)
    (real : Type) [SailReal real] (pc : Int) {err : Sail.Error exception}
    (hRun : (__DecodeA64 (real := real) pc q.word : SailM Unit) s = .error err t) :
    ∃ k, (decoder Empty).select q = some k ∧ ∃ e, lookup inventory k = some e ∧
      RunOK (ExecW s) (fun u => u.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone (faultFrame e) s u)
        (.error err t : EStateM.Result _ State Unit) := by
  obtain ⟨p, hp, ha⟩ := q.admitted
  obtain ⟨k, sel, e, hit, result, eff, hc, hd, _⟩ := run_registered q ready
  obtain ⟨x, _, _, c, member, _, eq⟩ := result
  have off := (faultChecks k e hit).1
  rw [eq real (fun h => by rw [off] at h; cases h) pc] at hRun
  exact ⟨k, sel, e, hit, case_failure hit eff hc hd c member real x (ready p hp ha).aarch64 hB hM
    ⟨start, Exception.restore_self _ _⟩ hRun⟩

/-- The signed taken-write bound for the selected descriptor, including
the synchronous end and debug-state check. -/
public theorem registered_taken (q : Query) {s t : State}
    (ready : ∀ p ∈ patterns, p.active q.word q.floor → Ready p.descriptor s)
    (start : ExecInv s s) (hB : DataMemoryBacked s) (hM : Mem.Store.MemPremises s)
    (real : Type) [SailReal real] (pc : Int)
    (hRun : (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) t) (hne : t.regs.PSTATE.EL ≠ 0#2) :
    ∃ k, (decoder Empty).select q = some k ∧ ∃ e, lookup inventory k = some e ∧
      ExcTakenDone (Cycle.takenWrites e.program.writes ++ callWrites e.program.calls ++ [.bInt .SEE]) s t := by
  obtain ⟨k, sel, e, hit, ok⟩ := registered_failure q ready start hB hM real pc hRun
  have done : ExcTakenDone (faultFrame e) s t :=
    (by simpa [RunOK, IsExceptionTaken] using ok.2 :
      t.regs.PSTATE.EL ≠ 0#2 → ExcTakenDone (faultFrame e) s t) hne
  obtain ⟨cls, receipt, endState, sync, debug⟩ := excTakenDone_of_insert_see
    (ws := e.program.writes.filter (fun l => decide (l ∈ s3DataLocs))) (faultChecks k e hit).2.2.2.1 done
  refine ⟨k, sel, e, hit, cls, exceptionOutcomeTaken_mono ?_ receipt, endState, sync, debug⟩
  intro l hl
  rcases List.mem_append.mp hl with hw | hsee
  · obtain ⟨hwrite, hdata⟩ := List.mem_filter.mp hw
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_filter.mpr
    refine ⟨hwrite, decide_eq_true ?_⟩
    rw [← censusLocs_eq_taken]
    exact List.mem_append_left _ (of_decide_eq_true hdata)
  · exact List.mem_append_right _ hsee

end IsaWitness.Std.RegistryV2.Sve
