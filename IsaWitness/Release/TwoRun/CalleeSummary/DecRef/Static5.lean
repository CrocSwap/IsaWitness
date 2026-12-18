/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.StaticSys
/-!
# `DecRef.Static5`: `WordStatic` of the Local trace words at steps 25-29 (D2309 C3)

Closed `decide +kernel` checks (`Push.wordStatic_of_ok`), split across modules for the per-run
budget.
-/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_25 : LineCert.WordStatic (word (idx 25)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_26 : LineCert.WordStatic (word (idx 26)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_27 : LineCert.WordStatic (word (idx 27)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

/-- `mrs x9, tpidr_el0` (`mi_free` + 40): a system-register read (`wordStatic_of_okR`). -/
theorem static_28 : LineCert.WordStatic (word (idx 28)) :=
  wordStatic_of_okR (by decide +kernel) (by decide +kernel) (by
    simp only [Std.Release.regFields357S, Std.Release.read357S,
      Std.Cycle.Proof.SysGen.NotImpDefEnc, Std.Cycle.Proof.NotPmxevCntrEnc]
    decide +kernel)

theorem static_29 : LineCert.WordStatic (word (idx 29)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
