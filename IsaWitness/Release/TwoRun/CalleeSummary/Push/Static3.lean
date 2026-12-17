/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Push.Static3`: `WordStatic` of push words 22, 23, 24, 25 (D2309 C1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_22 : LineCert.WordStatic (word 22) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_23 : LineCert.WordStatic (word 23) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_24 : LineCert.WordStatic (word 24) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_25 : LineCert.WordStatic (word 25) :=
  wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.Push
