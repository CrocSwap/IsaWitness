/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.TwoRunMemReadAlignedWH

/-! Two successful aligned GPR loads may return different bytes. The public memory,
choice counters and value-erased observations agree after both calls. -/
public section
namespace IsaWitness.Release.TwoRun.AlignedRead
export IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH (Backed scalar)
end IsaWitness.Release.TwoRun.AlignedRead
end
