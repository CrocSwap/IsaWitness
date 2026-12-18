/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static1`: `WordStatic` of words 5 to 9 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_5 : LineCert.WordStatic (word 5) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_6 : LineCert.WordStatic (word 6) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_7 : LineCert.WordStatic (word 7) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_8 : LineCert.WordStatic (word 8) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_9 : LineCert.WordStatic (word 9) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
