/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static2`: `WordStatic` of words 10 to 14 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_10 : LineCert.WordStatic (word 10) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_11 : LineCert.WordStatic (word 11) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_12 : LineCert.WordStatic (word 12) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_13 : LineCert.WordStatic (word 13) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_14 : LineCert.WordStatic (word 14) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
