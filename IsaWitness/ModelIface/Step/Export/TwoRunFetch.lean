/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.LeakKey
public import IsaWitness.ModelIface.Step.TwoRun.FetchPair
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Devices
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.MPAM
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1TranslateQueries2
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1Loops
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.S1Translate
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.WeakPair

/-!
# [X] `ModelIface.Step.Export.TwoRunFetch`: A64 EL0 `__FetchInstr` two-run pairing (D1678 b1)

Re-exports `fetchInstrRegs`, `ifetchSingleRead_pair`, and `fetchInstr_pair` for `Release.TwoRun`
to discharge `SFetchPairAt` (normal-return instruction fetch on backed public code memory under
AArch64 EL0 with software step off and `TablesPublic pubMem`).
-/

namespace IsaWitness.ModelIface.Step.TwoRun

/-- Reflexive register agreement for fetch pairs starting with equal registers. -/
public theorem userContentRegsEq_refl [IsaWitness.ModelIface.Step.StepFacts] (r : ArmFull.Regs) :
    IsaWitness.Std.Leak.UserContentRegsEq r r :=
  IsaWitness.Std.Leak.userContentRegsEq_refl r

end IsaWitness.ModelIface.Step.TwoRun
