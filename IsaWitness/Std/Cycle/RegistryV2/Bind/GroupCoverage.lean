/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyCovered
public import IsaWitness.Std.Cycle.RegistryV2.Bind.LegacyRun
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Sve

local notation "Covered" => LegacyCovered pinnedGroup fullInventory (both pinnedGroup fullInventory bundle)
local notation "fsqrt" => Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»

/-- Exact coverage, including the negative direction for the omitted FSQRT. -/
theorem legacy_covered_iff (f : Form) : Covered f ↔ f ≠ fsqrt := by
  constructor
  · rintro ⟨w, hit, _⟩ rfl
    have missing : fullInventory fsqrt = none := rfl
    rw [missing] at hit
    cases hit
  · intro ok
    have supported : f ∉ Forms.unsupported := fun h => ok (List.mem_singleton.mp h)
    have someRow : (fullInventory f).isSome = true := Forms.table_total f supported
    obtain ⟨w, hit⟩ := Option.isSome_iff_exists.mp someRow
    have key := legacy_lookup hit
    exact ⟨w, hit, key, (pinned_facts _ _ key).footprint,
      fun _ hs x => (legacy_run hit hs x).2.2⟩

theorem group_coverage {g : String} (notFP : g ≠ "__DecodeA64_DataProcFPSIMD")
    {f : Form} (mem : pinnedGroup f = g) : Covered f := by
  apply (legacy_covered_iff f).mpr
  rintro rfl
  exact notFP mem.symm

theorem dataProcReg_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_DataProcReg") :
    Covered f := group_coverage (by decide) mem

end
end IsaWitness.Std.RegistryV2.Bind
