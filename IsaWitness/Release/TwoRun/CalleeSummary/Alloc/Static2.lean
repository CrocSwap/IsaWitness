/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! Closed static checks for the allocation warm path. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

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

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
