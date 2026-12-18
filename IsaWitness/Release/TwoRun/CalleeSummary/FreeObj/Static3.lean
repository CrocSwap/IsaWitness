/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Code
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.StaticSys
/-! `FreeObj.Static3`: `WordStatic` of the free path's words at steps 15-19
(D2507), closed `decide +kernel` checks as `DecRef.Static*`. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export
set_option maxRecDepth 100000

theorem static_15 : LineCert.WordStatic (word (idx 15)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_16 : LineCert.WordStatic (word (idx 16)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_17 : LineCert.WordStatic (word (idx 17)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_18 : LineCert.WordStatic (word (idx 18)) :=
  Push.wordStatic_of_ok (by decide +kernel) (by decide +kernel)

theorem static_19 : LineCert.WordStatic (word (idx 19)) :=
  DecRef.wordStatic_of_okR (by decide +kernel) (by decide +kernel) (by
    simp only [Std.Release.regFields357S, Std.Release.read357S,
      Std.Cycle.Proof.SysGen.NotImpDefEnc, Std.Cycle.Proof.NotPmxevCntrEnc]
    decide +kernel)

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
