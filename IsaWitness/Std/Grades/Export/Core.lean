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

## Grade Validity Notice (MED-3, MED-4, LOW-3)
- **Canonical Grade Contracts**: ONLY the pinned contracts below count for a
  release security/fault grade:
  * `CT0Return` + `TwoRunStepFullP` / `TwoRunStepFull`
  * `CT1Spec` (requires `GradeConfig.Admissible cfg`, `cfg.dit = true`,
    `CT0Return`, concrete `PSTATE.DIT = 1#1`, pinned `isDitWord`/`isSveSmeWord`)
  * `CT2_R0_Spec`..`CT2_R4_Spec` (built on `CT0Return`, fixed `allGprLocs` /
    `calleeSavedLocs` / `nzcvLocs` / `fpSimdLocs` / `sveSmeLocs`, run-computed
    `runUsesFpSimd` / `runNoSveSme`)
  * `CT_S0_Spec` (requires `GradeConfig.Admissible cfg` + all 4 `SpecVariant`s)
  * `FR0_Spec`, `FR1_Spec`, `FR2_Spec` (fixed `AbortAt abortPC`, fixed
    `faultKindStep`, cycle-indexed `FaultedRunAt`)
  Earlier free-parameter stubs (`CT0`, `CT0Full`, `TwoRunStepP`, `CT1`,
  `CT2_R0`..`CT2_R4`, `CT_S0`, `FR0`..`FR2`) are DEPRECATED and retained only
  for C2f additive compatibility.
- **Research / On-Demand Interfaces (MED-4)**: `CT_S1` (`SpecModel`) and `CT_P`
  (`PhysLeakModel`) are research/on-demand interfaces only and CANNOT appear in
  a release security-grade claim. `CT_T` (`TimingEvidence`) is empirical only.
- **Canonical Architectural Observer (LOW-3)**: `gradeCycleObs` (write payload
  erased; MTE allocation tag conservatively kept observable) is canonical;
  `gradeEraseFull` and `GradeTimingRec` are tag-erasing projections.
-/
namespace IsaWitness.Std.Grades.Export.Core
end IsaWitness.Std.Grades.Export.Core
