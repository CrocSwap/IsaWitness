/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Rel
public import IsaWitness.Std.MemModel.Variant
public import IsaWitness.Std.MemModel.Exec
public import IsaWitness.Std.MemModel.Cat.Deps
public import IsaWitness.Std.MemModel.Cat.HwReqs
public import IsaWitness.Std.MemModel.Cat.AArch64

/-!
# L2 NVIDIA GB10 Axiomatic Memory Model Profile and C2 Conformance Premise

Layer-2 (chip-specific) instantiation of the L1 Armv8/v9 EL0 axiomatic memory
model (`IsaWitness.Std.MemModel.Cat.Consistent`) for NVIDIA GB10 (20-core
Grace: 10x Cortex-X925 `0xd85` r0p1 + 10x Cortex-A725 `0xd87` r0p1):

- **GB10 Variant Profile (`gb10Variant`, `gb10MixedVariant`)**:
  Measured via Linux EL0 MRS emulation on both Cortex-A725 (CPUs 0, 10) and
  Cortex-X925 (CPUs 5, 15); see `docs/memmodel/GB10-C2-LEDGER.md`:
  * `ID_AA64ISAR0_EL1.Atomic = 2` -> `lse = true`
  * `ID_AA64MMFR2_EL1.AT = 1` -> `lse2 = true`
  * `ID_AA64ISAR1_EL1.LRCPC = 2` -> `lrcpc = true`, `lrcpc2 = true`
  * `CTR_EL0 = 0x9444c004` -> `idc = true` (bit 28), `dic = false` (bit 29)
  * `ID_AA64PFR1_EL1.MTE = 1` (instruction-only `FEAT_MTE`, no allocation tags
    or tag-check faults; `FEAT_MTE2` `>= 2` absent) -> `memtag = false`
  * `ID_AA64MMFR0_EL1.ExS = 0`, `ID_AA64MMFR1_EL1.ETS = 0` -> `exs = false`,
    `ets2 = false`, `ets3 = false`
  * EL0 core scope -> `vmsa = false`, `ifetch = false`
- **Flag-usage note (Reviewer-2 L2 MED-1)**: In the current EL0 core `aarch64.cat`
  port (`Cat.Consistent`), only `mixed`, `exs`, `eis`, and `eos` are read by the
  model predicates. The remaining measured flags (`lse`, `lse2`, `lrcpc`,
  `lrcpc2`, `memtag`, `vmsa`, `ifetch`, `ets2`, `ets3`, `dic`, `idc`) are
  recorded profile metadata and currently inert in `Cat.Consistent` (until
  LSE2-`sm` / `ifetch` / VMSA extensions are wired in).
- **C2 Conformance Premise (`C2_GB10SiliconConforms`,
  `C2_GB10SiliconConformsMixed`)**:
  Named `Prop` statements ONLY (no Lean `axiom`, D1589).
-/
namespace IsaWitness.Chip.GB10.MemModel

set_option autoImplicit false
@[expose] public section

open IsaWitness.Std.MemModel

/-! ## GB10 EL0 Variant Profile (Measured from EL0 ID Registers) -/

/-- NVIDIA GB10 EL0 architectural variant profile (single-copy atomic core). -/
def gb10Variant : Variant :=
  { Variant.gb10EL0 with idc := true }

/-- NVIDIA GB10 EL0 architectural variant profile with mixed-size enabled. -/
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

/-! ## C2 Conformance Premise (Statement Only — No Axiom) -/

/-- **C2 Conformance Premise (L2, statement only — no axiom)**:
    Every EL0 candidate execution observed on NVIDIA GB10 silicon is permitted
    by `Cat.Consistent gb10Variant`. Backed by the hardware `litmus7` evidence
    ledger in `docs/memmodel/GB10-C2-LEDGER.md`. -/
def C2_GB10SiliconConforms {E : Type} (observed : CandidateExec E → Prop) : Prop :=
  ∀ ex : CandidateExec E, observed ex → Cat.Consistent gb10Variant ex

/-- Mixed-size variant of the C2 hardware conformance premise (statement only). -/
def C2_GB10SiliconConformsMixed {E : Type} (observed : CandidateExec E → Prop) : Prop :=
  ∀ ex : CandidateExec E, observed ex → Cat.Consistent gb10MixedVariant ex

end
end IsaWitness.Chip.GB10.MemModel
