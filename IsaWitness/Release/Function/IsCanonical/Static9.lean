/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_48 : LineCert.WordStatic (word 48) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_49 : LineCert.WordStatic (word 49) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
