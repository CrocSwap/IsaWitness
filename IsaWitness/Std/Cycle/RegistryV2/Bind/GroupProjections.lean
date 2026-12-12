/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.GroupCoverage
import all IsaWitness.Std.Cycle.AllForms.Defs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Sve
local notation "Covered" => LegacyCovered pinnedGroup fullInventory (both pinnedGroup fullInventory bundle)

theorem branchExcSys_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_BranchExcSys") :
    Covered f := group_coverage (by decide) mem

theorem dataProcImm_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_DataProcImm") :
    Covered f := group_coverage (by decide) mem

theorem loadStore_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_LoadStore") :
    Covered f := group_coverage (by decide) mem

theorem dataProcFPSIMD_coverage {f : Form} (_mem : pinnedGroup f = "__DecodeA64_DataProcFPSIMD")
    (ok : f ≠ Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary») :
    Covered f := (legacy_covered_iff f).mpr ok

theorem sveLegacy_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_SVE") :
    Covered f := group_coverage (by decide) mem

theorem reserved_coverage {f : Form} (mem : pinnedGroup f = "__DecodeA64_Reserved") :
    Covered f := group_coverage (by decide) mem

set_option maxRecDepth 20000 in
/-- Exactly the seven nonempty legacy groups. The counts describe the classifier
domain before the single FSQRT omission, and exclude the eight new SVE rows. -/
theorem legacy_group_counts :
    let gs := ["__DecodeA64_DataProcReg",
               "__DecodeA64_BranchExcSys",
               "__DecodeA64_DataProcImm",
               "__DecodeA64_LoadStore",
               "__DecodeA64_DataProcFPSIMD",
               "__DecodeA64_SVE",
               "__DecodeA64_Reserved"]
    let names := allForms.map pinnedGroup
    names.all (fun g => gs.contains g) = true ∧
      gs.map (fun g => (names.filter (· == g)).length) = [71, 62, 17, 213, 421, 1, 1] := by
  decide +kernel

end
end IsaWitness.Std.RegistryV2.Bind
