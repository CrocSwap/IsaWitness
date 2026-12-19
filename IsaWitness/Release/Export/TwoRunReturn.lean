/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetWord
public import IsaWitness.Release.TwoRun.RetWordDefs
public import IsaWitness.Release.TwoRun.BranchFrame

/-! Paired return instruction with separate readiness and persistent state predicates. -/

public section
namespace IsaWitness.Release.Export.TwoRunReturn
export IsaWitness.Release.TwoRun (brbeLocs)
export IsaWitness.Release.TwoRun (retX retX_encode)
export IsaWitness.Release.TwoRun.RetWord (retFp RetFrame RetStepInv)
end IsaWitness.Release.Export.TwoRunReturn
