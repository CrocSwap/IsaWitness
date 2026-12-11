/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Chip.GB10.VheWitness

public section

open ArmFull ArmFull.Functions IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- CPTR_EL3.ESM is zero in a GB10 state (decision 172).
Authority: GB10 does not implement FEAT_SME (`gb10_no_sme`), and CPTR_EL3.ESM is RES0 when FEAT_SME is not
implemented. It is the last gate before an EL0 `MSR SVCR` write (`HaveEL EL3 ∧ ESM = 0` → Undefined / trap to EL3),
so it retires the SVCR scope row. A premise, not a measurement: GB10's measured firmware state has no CPTR_EL3 mask.
Consistent kernel evidence (not an ID-register read): the kernel boot log of the current GB10 boot (2026-10-25, kernel
7.0.0-1019-nvidia, captured 2026-12-11) does not report SME among its detected CPU features, although the kernel
is built with CONFIG_ARM64_SME=y. -/
def Gb10CptrEl3EsmRes0 (s : State) : Prop :=
  _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1

theorem gb10CptrEl3EsmRes0_iff (s : State) :
    Gb10CptrEl3EsmRes0 s ↔ _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get s.regs) = 0#1 := Iff.rfl

/-- The premise holds on the GB10 VHE witness (non-vacuity). -/
theorem gb10CptrEl3EsmRes0_vheWitness (see : Int) : Gb10CptrEl3EsmRes0 (vheWitness see) := by
  rw [gb10CptrEl3EsmRes0_iff]
  change _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get (default : State).regs) = _
  decide

/-- SCR_EL3.PIEn is zero in a GB10 state (decision 172).
Authority: GB10 implements neither FEAT_S1PIE nor FEAT_S1POE, and SCR_EL3.PIEn is RES0 when neither is
implemented. It is the last gate before an EL0 `MSR POR_EL0` write (`HaveEL EL3 ∧ PIEn = 0` → Undefined / trap to
EL3), so it retires the POR_EL0 scope row. A premise, not a measurement: the measured firmware SCR_EL3 mask
(`firmware.scrEl3`, bits 0, 1, 10, 18, 62) does not cover PIEn (bit 45).
Consistent kernel evidence (not an ID-register read): the kernel boot log of the current GB10 boot (2026-10-25, kernel
7.0.0-1019-nvidia, captured 2026-12-11) does not report S1POE among its detected CPU features, although the kernel
is built with CONFIG_ARM64_POE=y. -/
def Gb10ScrPienRes0 (s : State) : Prop :=
  _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1

theorem gb10ScrPienRes0_iff (s : State) :
    Gb10ScrPienRes0 s ↔ _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get s.regs) = 0#1 := Iff.rfl

/-- The premise holds on the GB10 VHE witness (non-vacuity). -/
theorem gb10ScrPienRes0_vheWitness (see : Int) : Gb10ScrPienRes0 (vheWitness see) := by
  rw [gb10ScrPienRes0_iff]
  change _get_SCR_EL3_Type_PIEn (completeWord scrMask vheWitnessChoices.scrUnmeasured.value) = _
  decide

end IsaWitness.Chip.GB10

end
