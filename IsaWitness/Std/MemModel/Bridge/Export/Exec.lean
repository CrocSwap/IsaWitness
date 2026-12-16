/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ExecVal
public import IsaWitness.Std.MemModel.Interface.Thread
@[expose] public section
/-!
# AX-bridge B3 export: the candidate execution of a Sail run

`runExec log m` is the candidate execution of a Sail event log `log` run from memory `m`: byte
events of the accesses `Thread.armCls` classifies as explicit, initial writes holding `m`, `po`
in log order. `runHwRun` is its C2 run record (`Conformance.HwRun`).

* `exec_wellFormed`: it is well-formed for every variant; `runHwRun_realizes` is C2's
  `Conformance.Realizes` for it (the content of O-B3a).
* `exec_val`: every event's value is the byte Sail wrote or read (read values are the replay of
  the earlier logged writes on `m`, which is the memory Sail reads, `MemReify`), when every logged
  write with a value is classified and every access lies below `2 ^ 64`.

Scope: single-thread internal axioms only (no barriers, register events or dependencies; see
`Bridge.Exec`). Chip-agnostic (D1629).
-/

open Sail

namespace IsaWitness.Std.MemModel.Bridge

/-- The candidate execution of a Sail log run from memory `m`. -/
abbrev runExec (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    CandidateExec (Thread.BEv (Thread.bytesOfLog Thread.armCls log m 0 0)) :=
  Thread.toExec _ (Thread.memFn m)

/-- The C2 run record of a Sail log run from memory `m` (single-threaded by construction). -/
def runHwRun (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8)) :
    Conformance.HwRun :=
  ⟨_, runExec log m, True⟩

theorem exec_wellFormed (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    (Thread.toExec bs m0).WellFormed v :=
  Thread.toExec_wellFormed v m0

theorem runHwRun_realizes (v : Variant) (log : List Sail.ConcurrencyInterfaceV1.Event)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    Conformance.Realizes v (runHwRun log m) (runHwRun log m).exec :=
  ⟨rfl, Thread.toExec_wellFormed v _⟩

theorem exec_val (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
    (hc : ∀ e ∈ log, Thread.Covered Thread.armCls e) (hr : ∀ e ∈ log, Thread.InRange e)
    (i : Fin (Thread.bytesOfLog Thread.armCls log m 0 0).length) :
    Thread.evVal (Thread.memFn m) (.inl i) = (Thread.bytesOfLog Thread.armCls log m 0 0)[i].val :=
  Thread.toExec_val Thread.armCls log m hc hr i

end IsaWitness.Std.MemModel.Bridge
