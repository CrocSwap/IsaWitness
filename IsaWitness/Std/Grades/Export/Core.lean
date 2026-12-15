/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.Observer
public import IsaWitness.Std.Grades.Interface.Relation
public import IsaWitness.Std.Grades.Interface.CT0
public import IsaWitness.Std.Grades.Interface.Config
public import IsaWitness.Std.Grades.Interface.CT1
public import IsaWitness.Std.Grades.Interface.CT2
public import IsaWitness.Std.Grades.Interface.Speculative
public import IsaWitness.Std.Grades.Interface.Evidence
public import IsaWitness.Std.Grades.Interface.Fault
public import IsaWitness.Std.Grades.Lift
public import IsaWitness.Std.Grades.Witnesses.CT0
public import IsaWitness.Std.Grades.Witnesses.AllGrades

/-!
# Export Root for `IsaWitness.Std.Grades` (D1634/D1640, Deliverables 1 & 2)

## Grade Validity Notice (HIGH-E..I, MED-3..9, LOW-3)
- **Canonical Grade Contracts**: ONLY the pinned `*_G` / `CT0G` contracts below
  count for a release security/fault grade:
  * `CT0G` (`InvAdmissible` + `CT0Return`) + `TwoRunStepFullP` / `TwoRunStepFull`
  * `CT1G` (`GradeConfig.Admissible` + `cfg.dit = true` + `CT0G` + `ImageBound`
    + concrete `PSTATE.DIT = 1#1` + `isDitWordV2` + `isSveSmeWordV2` + two-run
    operand agreement `insnOperandLocs`)
  * `CT2_R0_G`..`CT2_R4_G` (`CT0G` + `ImageBound` + `ResiduePolicy.WellFormed`
    + fixed architectural lists + run-computed FP/SIMD & SVE/SME checks)
  * `CT_S0_G` (`GradeConfig.Admissible` + address-indexed `checkSlsAtAddr` for
    `RET`/`BR`/`BLR`/`ERET` + `checkSpectreV1AtAddr` for `B.cond`/`CBZ`/`CBNZ`/
    `TBZ`/`TBNZ` at fallthrough & target + `cfg.csv2 ∧ bhbMitigated` +
    `cfg.ssbs ∧ PSTATE.SSBS = 0#1`)
  * `FR0_G`, `FR1_G`, `FR2_G` (non-empty `inv`, program-location `checkPC` with
    rejection-to-abort edge, corrupt-then-execute `faultThenStep`, non-empty
    ABI register/memory outputs)
  All earlier stubs (`CT0`, `CT0Full`, `CT0ToReturn`, `TwoRunStepP`, `CT1`,
  `CT1Spec`, `CT2_R0`..`CT2_R4`, `CT2_R*_Spec`, `CT_S0`, `CT_S0_Spec`,
  `FR0`..`FR2`, `FR*_Spec`) are DEPRECATED and retained solely for C2f additive
  compatibility.
- **Research / On-Demand Interfaces (MED-4)**: `CT_S1` (`SpecModel`) and `CT_P`
  (`PhysLeakModel`) are research/on-demand interfaces only and CANNOT appear in
  a release security-grade claim. `CT_T` (`TimingEvidence`) is empirical only.
- **Canonical Architectural Observer (LOW-3)**: `gradeCycleObs` (write payload
  erased; MTE allocation tag conservatively kept observable) is canonical;
  `gradeEraseFull` and `GradeTimingRec` are tag-erasing projections.
-/
namespace IsaWitness.Std.Grades.Export.Core
end IsaWitness.Std.Grades.Export.Core
