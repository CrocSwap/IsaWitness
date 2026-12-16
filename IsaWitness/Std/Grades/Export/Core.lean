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

## Canonical V3 Grade Contracts (HIGH-E..O, MED-3..14, LOW-3..10)
ONLY the pinned **V3** contracts below count for a release security/fault grade
(no caller-chosen `retPC`; return is bound to ABI `ReturnFrom s` = `PC = x30 ∧
SP_EL0 = entry SP_EL0`):
- **CT0**: `CT0V3` (`InvAdmissibleV3` + liveness + full-run/prefix CT0 to
  `ReturnFrom s`) + `TwoRunStepFullP` / `TwoRunStepFull`
- **CT1**: `CT1V3` (`GradeConfig.Admissible` + `cfg.dit = true` + `CT0V3` +
  `ImageBoundV3` + `PSTATE.DIT = 1#1` + `isDitWordV2` + `isSveSmeWordV2` +
  `insnOperandLocsV3` covering GPR, FP/SIMD/SVE, and FP ld/st base GPRs)
- **CT2**: complete ladder `CT2_R0_V3`, `CT2_R1_V3`, `CT2_R2_V3`, `CT2_R3_V3`,
  `CT2_R4_V3` (`CT0V3` + `ImageBoundV3` + `ResiduePolicy.WellFormedV2` + fixed
  architectural register sets + run-computed FP/SIMD & SVE/SME checks)
- **CT-S0**: `CT_S0_V3` (`GradeConfig.Admissible` + `ImageBoundV3` +
  `checkCodeClosedV3` incl. fallthroughs + `checkSlsAtAddrV2` incl. PAuth +
  `checkSpectreV1AtAddrV2` incl. `BC.cond` + `checkBhbEntryV2` requiring
  `CLRBHB` + runtime `PSTATE.SSBS = 0#1`)
- **FR0 / FR1 / FR2**: `FR0_V3`, `FR1_V3`, `FR2_V3` (`OutSpecWellFormed` with
  `outLocs ⊆ x0..x8` and positive-size bounded `outMem`, liveness, fixed
  `OutputsMatch`, decided `checkVal` at `checkPC` with rejection-to-abort edge,
  corrupt-then-execute `FaultedRunFrom` at own halt)

All earlier stubs (`CT0`, `CT0Full`, `CT0ToReturn`, `CT0Return`, `CT0G`,
`CT0V2`, `TwoRunStepP`, `CT1`, `CT1Spec`, `CT1G`, `CT1V2`, `CT2_R0`..`R4`,
`CT2_R*_Spec/G/V2`, `CT_S0`, `CT_S0_Spec/G/V2`, `FR0`..`FR2`, `FR*_Spec/G/V2`)
are DEPRECATED and retained solely for C2f additive compatibility.
- **Research / On-Demand Interfaces (MED-4)**: `CT_S1` (`SpecModel`) and `CT_P`
  (`PhysLeakModel`) CANNOT appear in a release claim. `CT_T` is empirical only.
- **Canonical Architectural Observer (LOW-3)**: `gradeCycleObs` (write payload
  erased; MTE tag conservatively kept observable).
-/
namespace IsaWitness.Std.Grades.Export.Core
end IsaWitness.Std.Grades.Export.Core
