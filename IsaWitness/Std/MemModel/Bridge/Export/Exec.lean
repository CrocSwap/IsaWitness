/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Exec
public section
/-!
# AX-bridge B3 export: the candidate execution of a Sail run

`exec_wellFormed`: the byte-event candidate execution `Thread.toExec bs m0` of a run's logged
explicit accesses is well-formed for every variant: the content of C2's obligation O-B3a
(`Conformance.Realizes`). Chip-agnostic (D1629).
-/

namespace IsaWitness.Std.MemModel.Bridge

theorem exec_wellFormed (v : Variant) (bs : List Thread.BAcc) (m0 : Addr → BitVec 8) :
    (Thread.toExec bs m0).WellFormed v :=
  Thread.toExec_wellFormed v m0

end IsaWitness.Std.MemModel.Bridge
