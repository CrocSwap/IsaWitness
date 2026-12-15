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

## Grade Validity Notice (MED-3 & LOW-3)
- **Canonical CT0 / Two-Run Contracts**: ONLY `CT0ToReturn` (fixed public return
  address `ReturnTo retPC`, well-formed `SecPolicy.ofLocs`, equal length, final
  PC, halting equivalence, and prefix trace/PC/progress equivalence) and
  `TwoRunStepFullP` / `TwoRunStepFull` count for a security grade.
  The earlier D1 fragments `CT0`, `CT0Full` (free-`halt`), and `TwoRunStepP`
  are DEPRECATED and retained only for C2f additive compatibility.
- **Canonical Architectural Observer**: `gradeCycleObs` (erasing write payload
  `value` while conservatively keeping MTE allocation `tag` observable) is the
  canonical architectural observer; `gradeEraseFull` and `GradeTimingRec` are
  tag-erasing projections.
-/
namespace IsaWitness.Std.Grades.Export.Core
end IsaWitness.Std.Grades.Export.Core
