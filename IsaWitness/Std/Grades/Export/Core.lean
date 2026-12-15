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

## Grade Validity Notice (HIGH-E..M, MED-3..13, LOW-3..8)
- **Canonical Grade Contracts**: ONLY the pinned `*_V2` / `CT0V2` contracts
  below count for a release security/fault grade:
  * `CT0V2` (`InvAdmissibleV2` memory-or-register secrets + `CT0Return`) +
    `TwoRunStepFullP` / `TwoRunStepFull`
  * `CT1V2` (`GradeConfig.Admissible` + `cfg.dit = true` + `CT0V2` +
    `ImageBound` + concrete `PSTATE.DIT = 1#1` + `isDitWordV2` +
    `isSveSmeWordV2` + `insnOperandLocsV2` covering GPR/FP/SIMD/SVE operands)
  * `CT2_R0_V2`..`CT2_R4_V2` (`CT0V2` + `ImageBound` + bounded
    `ResiduePolicy.WellFormedV2` capped at `maxDeclSecretMemBytes` + fixed
    architectural lists + run-computed FP/SIMD & SVE/SME checks)
  * `CT_S0_V2` (`GradeConfig.Admissible` + `ImageBound` + `checkCodeClosed` +
    address-indexed `checkSlsAtAddrV2` incl. PAuth + `checkSpectreV1AtAddrV2`
    incl. `BC.cond` + `checkBhbEntryV2` requiring `CLRBHB` + runtime
    `PSTATE.SSBS = 0#1`)
  * `FR0_V2`, `FR1_V2`, `FR2_V2` (fixed reference-output `OutputsMatch` over
    non-empty ABI outputs, decided `checkVal` at `checkPC` with rejection-to-
    abort edge, second agreeing check at `checkPC₂` in `FR1_V2`, corrupt-then-
    execute `faultThenStep` compared at own halt `FaultedRunToHalt` in `FR2_V2`)
  All earlier stubs are DEPRECATED and retained solely for C2f compatibility.
- **Research / On-Demand Interfaces (MED-4)**: `CT_S1` (`SpecModel`) and `CT_P`
  (`PhysLeakModel`) are research/on-demand interfaces only and CANNOT appear in
  a release security-grade claim. `CT_T` (`TimingEvidence`) is empirical only.
- **Canonical Architectural Observer (LOW-3)**: `gradeCycleObs` (write payload
  erased; MTE allocation tag conservatively kept observable) is canonical;
  `gradeEraseFull` and `GradeTimingRec` are tag-erasing projections.
-/
namespace IsaWitness.Std.Grades.Export.Core
end IsaWitness.Std.Grades.Export.Core
