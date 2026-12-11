/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness

public section

open ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- SCR_EL3.GCSEn (bit 39) is zero in a GB10 state.
Authority: GB10 does not implement FEAT_GCS (`gb10_no_gcs`), and SCR_EL3.GCSEn is RES0 when FEAT_GCS is not
implemented; the measured firmware SCR_EL3 mask does not cover bit 39. -/
def Gb10ScrGcsEnRes0 (s : State) : Prop :=
  _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1

theorem gb10ScrGcsEnRes0_iff (s : State) :
    Gb10ScrGcsEnRes0 s ↔ _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get s.regs) = 0#1 := Iff.rfl

/-- The premise holds on the GB10 VHE witness (non-vacuity). -/
theorem gb10ScrGcsEnRes0_vheWitness (see : Int) : Gb10ScrGcsEnRes0 (vheWitness see) := by
  rw [gb10ScrGcsEnRes0_iff]
  change _get_SCR_EL3_Type_GCSEn (completeWord scrMask vheWitnessChoices.scrUnmeasured.value) = _
  decide

end IsaWitness.Chip.GB10
end
