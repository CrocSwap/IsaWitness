/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Rel
public import IsaWitness.Std.MemModel.Variant
public import IsaWitness.Std.MemModel.Exec
public import IsaWitness.Std.MemModel.Cat.Deps
public import IsaWitness.Std.MemModel.Cat.HwReqs
public import IsaWitness.Std.MemModel.Cat.AArch64

/-!
# L2 NVIDIA GB10 Axiomatic Memory Model Configuration (D1629/D1631)

Layer-2 (chip-specific) configuration values ONLY for NVIDIA GB10 (20-core
Grace: 10x Cortex-X925 `0xd85` r0p1 + 10x Cortex-A725 `0xd87` r0p1).
Per D1629/D1631, L2 supplies only `Variant` config values, admissibility proofs
(`ChipMemConfig`), and the hardware evidence ledger
(`docs/memmodel/GB10-C2-LEDGER.md`); the generic conformance statement lives at
L1 (`IsaWitness.Std.MemModel.Conformance.Conforms`).

- **Measured EL0 ID registers** (Linux EL0 MRS emulation on Cortex-A725 CPUs 0,
  10 and Cortex-X925 CPUs 5, 15; see `docs/memmodel/GB10-C2-LEDGER.md`):
  * `ID_AA64ISAR0_EL1.Atomic = 2` -> `lse = true`
  * `ID_AA64MMFR2_EL1.AT = 1` -> `lse2 = true`
  * `ID_AA64ISAR1_EL1.LRCPC = 2` -> `lrcpc = true`, `lrcpc2 = true`
  * `CTR_EL0 = 0x9444c004` -> `idc = true` (bit 28), `dic = false` (bit 29)
  * `ID_AA64PFR1_EL1.MTE = 1` (instruction-only `FEAT_MTE`, no allocation tags
    or tag-check faults; `FEAT_MTE2` `>= 2` absent) -> `memtag = false`
  * `ID_AA64MMFR0_EL1.ExS = 0`, `ID_AA64MMFR1_EL1.ETS = 0` (EL0-masked view)
  * EL0 core scope -> `vmsa = false`, `ifetch = false`
- **Flag-usage note (Reviewer-2 L2 MED-1)**: In the current EL0 core
  `aarch64.cat` port (`Cat.Consistent`), only `mixed`, `exs`, `eis`, and `eos`
  are read by the model predicates; the remaining flags are recorded profile
  metadata and currently inert in `Cat.Consistent`.
-/
namespace IsaWitness.Chip.GB10.MemModel

set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.MemModel

/-! ## GB10 EL0 Variant Configuration Values -/

/-- NVIDIA GB10 EL0 architectural variant configuration (single-copy atomic). -/
def gb10Variant : Variant :=
  { mixed := false
  , lse := true
  , lse2 := true
  , lrcpc := true
  , lrcpc2 := true
  , memtag := false
  , vmsa := false
  , ifetch := false
  , idc := true
  , dic := false
  }

/-- NVIDIA GB10 EL0 architectural variant configuration with mixed-size enabled. -/
def gb10MixedVariant : Variant :=
  { gb10Variant with mixed := true }

theorem gb10Variant_lse : gb10Variant.lse = true := rfl
theorem gb10Variant_lse2 : gb10Variant.lse2 = true := rfl
theorem gb10Variant_lrcpc : gb10Variant.lrcpc = true := rfl
theorem gb10Variant_lrcpc2 : gb10Variant.lrcpc2 = true := rfl
theorem gb10Variant_idc : gb10Variant.idc = true := rfl
theorem gb10Variant_no_dic : gb10Variant.dic = false := rfl
theorem gb10Variant_no_memtag : gb10Variant.memtag = false := rfl
theorem gb10Variant_no_vmsa : gb10Variant.vmsa = false := rfl
theorem gb10Variant_no_ifetch : gb10Variant.ifetch = false := rfl
theorem gb10Variant_nonMixed : gb10Variant.mixed = false := rfl
theorem gb10MixedVariant_mixed : gb10MixedVariant.mixed = true := rfl

/-! ## L1 Admissibility Proofs & `ChipMemConfig` Instances -/

theorem gb10Variant_admissible : Variant.Admissible gb10Variant := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun h => Bool.noConfusion h, rfl, rfl⟩

theorem gb10MixedVariant_admissible : Variant.Admissible gb10MixedVariant := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun h => Bool.noConfusion h, rfl, rfl⟩

/-- GB10 L2 instance of the generic L1 `ChipMemConfig` (standard EL0). -/
def gb10MemConfig : ChipMemConfig :=
  { variant := gb10Variant, admissible := gb10Variant_admissible }

/-- GB10 L2 instance of the generic L1 `ChipMemConfig` (mixed-size EL0). -/
def gb10MixedMemConfig : ChipMemConfig :=
  { variant := gb10MixedVariant, admissible := gb10MixedVariant_admissible }

end
end IsaWitness.Chip.GB10.MemModel
