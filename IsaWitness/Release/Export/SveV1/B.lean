/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.B.Ld1bBi
public import IsaWitness.Release.Export.SveV1.B.Ld1bBr
public import IsaWitness.Release.Export.SveV1.B.St1bBi
public import IsaWitness.Release.Export.SveV1.B.St1bBr
public import IsaWitness.Release.Export.SveV1.Libc

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms byteFacts)
set_option autoImplicit false

theorem byteStepFacts : ByteFacts (inventory bytePrograms) :=
  byteFacts ld1bBrStep ld1bBiStep st1bBrStep st1bBiStep

theorem selectedWord {k : DeltaKey} {w : BitVec 32} {floor : Option Int} {s : State}
    (hit : select w floor = some (.extra k)) (ready : Ready k s) :
    WordResult (inventory bytePrograms k) w s :=
  wordOfSelection (registerFacts bytePrograms) byteStepFacts hit ready

theorem Libc.decodedAt {pc : Nat} {w : BitVec 32} {k : DeltaKey}
    (site : (pc, w, k) ∈ Libc.sites) {s : State} (ready : Ready k s) :
    WordResult (inventory bytePrograms k) w s :=
  Libc.wordAt byteStepFacts site ready

end IsaWitness.Std.SveV1
