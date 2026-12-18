/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
@[expose] public section
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.TwoRun.CalleeSummary

theorem static_50 : LineCert.WordStatic (word 50) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_51 : LineCert.WordStatic (word 51) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_52 : LineCert.WordStatic (word 52) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.Function.IsCanonical
