/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Variant

/-!
# Generic L1 Security-Grade Hardware Configuration (D1629/D1640, [F])

Chip-agnostic hardware capability record (`GradeConfig`) and admissibility
predicate (`GradeConfig.Admissible`). L2 chip packages (e.g. GB10) supply ONLY
configuration values, an `Admissible` proof, and their evidence ledger.
-/
@[expose] public section
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- Chip-agnostic hardware capability configuration for security grades. -/
structure GradeConfig where
  dit : Bool
  sb : Bool
  ssbs : Bool
  csv2 : Bool
  csv3 : Bool
  bti : Bool
  pac : Bool
  memConfig : IsaWitness.Std.MemModel.ChipMemConfig

/-- L1 admissibility predicate for `GradeConfig` (D1629). -/
def GradeConfig.Admissible (cfg : GradeConfig) : Prop :=
  (cfg.csv3 = true → cfg.csv2 = true) ∧
  IsaWitness.Std.MemModel.Variant.Admissible cfg.memConfig.variant

end IsaWitness.Std.Grades
