/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S7
import IsaWitness.Cycle.Proof.S7Complete
import IsaWitness.Cycle.Proof.S7Sound
import IsaWitness.Cycle.Proof.S7DecodeAgrees

public section

/-! [X] (Release input) The signed S7 statements of `Cycle.Interface.S7`: soundness, completeness
(S7b) and decode agreement, proved by the private `Cycle.Proof.{S7Sound, S7Complete,
    S7DecodeAgrees}`. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.S7

theorem classifySound : IsaWitness.Std.Cycle.s7_classify_sound_stmt :=
  IsaWitness.Std.Cycle.s7_classify_sound_holds

theorem classifyDecodeAgrees : IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees_stmt :=
  IsaWitness.Std.Cycle.Proof.s7_classify_decode_agrees_holds

theorem classifyComplete : IsaWitness.Std.Cycle.Proof.s7_classify_complete_stmt :=
  @IsaWitness.Std.Cycle.Proof.s7_classify_complete

end IsaWitness.Export.S7
