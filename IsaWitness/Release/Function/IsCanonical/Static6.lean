/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_36 : LineCert.WordStatic (word 36) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_37 : LineCert.WordStatic (word 37) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_38 : LineCert.WordStatic (word 38) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
