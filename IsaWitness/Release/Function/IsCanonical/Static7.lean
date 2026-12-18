/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_39 : LineCert.WordStatic (word 39) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_40 : LineCert.WordStatic (word 40) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_41 : LineCert.WordStatic (word 41) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
