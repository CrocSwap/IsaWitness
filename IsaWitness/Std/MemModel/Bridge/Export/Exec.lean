/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecWitness
public import IsaWitness.Std.MemModel.Bridge.ExecRead
public import IsaWitness.Std.MemModel.Interface.Thread
@[expose] public section
/-!
# AX-bridge B3 export: the candidate execution of a Sail run

`runExec log m` is the candidate execution of a Sail event log `log` run from memory `m`: byte
events of the accesses `Thread.armCls` classifies as explicit, initial writes holding `m`, `po`
in log order. `runHwRun log m st` is its C2 run record (`Conformance.HwRun`), with the
single-threaded predicate `st` supplied by the deployment (reviewer-2 MED-2): the replay is the
real memory only if no other agent writes those bytes during the run.

* `exec_wellFormed`: it is well-formed for every variant; `runHwRun_realizes` is C2's
  `Conformance.Realizes` for it (the content of O-B3a).
* `exec_singlePE`: it is a `SinglePE.SinglePEExec` for every variant (the content of O-B3b);
  `realizes_obligation` and `singlePE_obligation` discharge C2's O-B3a and O-B3b for every
  deployment predicate whose runs are Sail-log runs.
* `exec_val`: every event's value is the byte Sail wrote or read (read values are the replay of
  the earlier logged writes on `m`, which is the memory Sail reads, `MemReify`), when every logged
  write with a value is classified and every access lies below `2 ^ 64`. (A run with a hardware
translation-table update, `AK_ttw` write, is not `Covered`; reviewer-2 LOW-1.)

The read values are the run's (reviewer-2 MED-1): `Thread.read_after` shows that after a
`MemReify` prefix that logged `d`, a successful Sail read returns `readList (replayWrites d m)`,
which is what `bytesOfLog` gives that read (`Thread.bytesOfLog_append`).

Non-vacuity: `Witness` (a 1-byte store forwarded to an 8-byte load) satisfies all of these.

Scope: single-thread internal axioms only (no barriers, register events or dependencies; see
`Bridge.Exec`). Chip-agnostic (D1629).
-/

open Sail

namespace IsaWitness.Std.MemModel.Bridge

/-- The candidate execution of a Sail log run from memory `m`. -/
abbrev runExec (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    CandidateExec (Thread.BEv (Thread.bytesOfLog Thread.armCls log m 0 0)) :=
  Thread.toExec _ (Thread.memFn m)

/-- The C2 run record of a Sail log run from memory `m`, single-threaded when `st` holds. -/
def runHwRun (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
    (st : Prop) : Conformance.HwRun :=
  ⟨_, runExec log m, st⟩

theorem exec_wellFormed (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    (Thread.toExec bs m0).WellFormed v :=
  Thread.toExec_wellFormed v m0

theorem runHwRun_realizes (v : Variant) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) (st : Prop) :
    Conformance.Realizes v (runHwRun log m st) (runHwRun log m st).exec :=
  ⟨rfl, Thread.toExec_wellFormed v _⟩

theorem exec_singlePE (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    Nonempty (SinglePE.SinglePEExec v (Thread.toExec bs m0)) :=
  ⟨Thread.toExec_singlePE v m0⟩

/-- A deployment predicate whose executed runs are Sail-log runs. -/
def SailRuns (Executes : Conformance.HwRun → Prop) : Prop :=
  ∀ x, Executes x → ∃ log m st, x = runHwRun log m st

/-- O-B3a for a deployment whose runs are Sail-log runs. -/
theorem realizes_obligation (v : Variant) (Executes : Conformance.HwRun → Prop)
    (h : SailRuns Executes) : Conformance.BridgeRealizesObligation v Executes := by
  intro x hx
  obtain ⟨log, m, st, rfl⟩ := h x hx
  exact runHwRun_realizes v log m st

/-- O-B3b for a deployment whose runs are Sail-log runs. -/
theorem singlePE_obligation (v : Variant) (Executes : Conformance.HwRun → Prop)
    (h : SailRuns Executes) : Conformance.BridgeSinglePEObligation v Executes := by
  intro x hx _
  obtain ⟨log, m, st, rfl⟩ := h x hx
  exact exec_singlePE v _ _

theorem exec_val (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
    (hc : ∀ e ∈ log, Thread.Covered Thread.armCls e) (hr : ∀ e ∈ log, Thread.InRange e)
    (i : Fin (Thread.bytesOfLog Thread.armCls log m 0 0).length) :
    Thread.evVal (Thread.memFn m) (.inl i) = (Thread.bytesOfLog Thread.armCls log m 0 0)[i].val :=
  Thread.toExec_val Thread.armCls log m hc hr i

end IsaWitness.Std.MemModel.Bridge
