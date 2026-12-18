/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! `FreeObj.Static1`: `WordStatic` of the free path's words at steps 5-9
(D2507), closed `decide +kernel` checks as `DecRef.Static*`. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_5 : LineCert.WordStatic (word (idx 5)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_6 : LineCert.WordStatic (word (idx 6)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_7 : LineCert.WordStatic (word (idx 7)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_8 : LineCert.WordStatic (word (idx 8)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_9 : LineCert.WordStatic (word (idx 9)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
