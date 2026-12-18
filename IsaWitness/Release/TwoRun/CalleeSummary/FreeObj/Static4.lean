/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Code
/-! `FreeObj.Static4`: `WordStatic` of the free path's words at steps 20-24
(D2507), closed `decide +kernel` checks as `DecRef.Static*`. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_20 : LineCert.WordStatic (word (idx 20)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_21 : LineCert.WordStatic (word (idx 21)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_22 : LineCert.WordStatic (word (idx 22)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_23 : LineCert.WordStatic (word (idx 23)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_24 : LineCert.WordStatic (word (idx 24)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
