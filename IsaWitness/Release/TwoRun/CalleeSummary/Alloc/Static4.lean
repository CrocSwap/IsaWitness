/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! Closed static checks for the allocation warm path. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_20 : LineCert.WordStatic (word 20) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_21 : LineCert.WordStatic (word 21) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_22 : LineCert.WordStatic (word 22) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_23 : LineCert.WordStatic (word 23) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_24 : LineCert.WordStatic (word 24) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
