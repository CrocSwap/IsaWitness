/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! Closed static checks for the allocation warm path. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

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

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
