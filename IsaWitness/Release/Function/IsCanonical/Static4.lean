/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-!
# `Release.Function.IsCanonical.Static4`: `WordStatic` of words 21 to 25 (D2496 Ph1)

Closed `decide +kernel` checks, split across modules for the per-run budget.
-/
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_21 : LineCert.WordStatic (word 21) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_22 : LineCert.WordStatic (word 22) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_23 : LineCert.WordStatic (word 23) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_24 : LineCert.WordStatic (word 24) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_25 : LineCert.WordStatic (word 25) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
