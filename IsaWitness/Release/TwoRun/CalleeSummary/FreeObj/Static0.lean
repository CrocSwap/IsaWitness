/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! `FreeObj.Static0`: `WordStatic` of the free path's words at steps 0-4
(D2507), closed `decide +kernel` checks as `DecRef.Static*`. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_0 : LineCert.WordStatic (word (idx 0)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_1 : LineCert.WordStatic (word (idx 1)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_2 : LineCert.WordStatic (word (idx 2)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_3 : LineCert.WordStatic (word (idx 3)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_4 : LineCert.WordStatic (word (idx 4)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
