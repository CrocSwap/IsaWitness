/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.S7

/-! # Cycle (private): S7a, `classify` is sound.
Ported verbatim from v10 `IsaWitness/Std/Cycle/Defs.lean` (D713); the signed statement is
`Cycle.Interface.S7.s7_classify_sound_stmt`. -/

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

public section

/-- **S7a (`classify_sound`)** — proved directly from `FormSpec.encode_onto`. -/
theorem s7_classify_sound (inv : InventoryWitnesses) (w : BitVec 32)
    (d : DecodedForm inv) (h : classify inv w = some d) :
    d.witness.spec.encode d.fields = w := by
  unfold classify at h
  split at h
  · contradiction
  · rename_i f _
    split at h
    · contradiction
    · rename_i W _
      split at h
      · rename_i hm
        injection h with hd
        subst hd
        exact Classical.choose_spec (W.spec.encode_onto w hm.1 hm.2)
      · contradiction

/-- S7a as its signed statement. -/
theorem s7_classify_sound_holds : s7_classify_sound_stmt := s7_classify_sound

end

end IsaWitness.Std.Cycle
