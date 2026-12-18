/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! Closed static checks for the allocation warm path. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_15 : LineCert.WordStatic (word 15) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_16 : LineCert.WordStatic (word 16) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_17 : LineCert.WordStatic (word 17) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_18 : LineCert.WordStatic (word 18) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_19 : LineCert.WordStatic (word 19) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
