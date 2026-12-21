/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.TwoRunMemReadUnalignedWH

/-! Unaligned 64-bit pair loads. The second through sixteenth reads may change
their alignment flag according to a shared architectural choice. -/
public section
namespace IsaWitness.Release.TwoRun.UnalignedRead
export IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH.Crossing (LaneReady Ready pair)
end IsaWitness.Release.TwoRun.UnalignedRead
end
