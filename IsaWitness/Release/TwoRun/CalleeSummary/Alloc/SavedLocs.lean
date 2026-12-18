/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Code
public import IsaWitness.Release.Export.SvebLdpAvoid
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
def zLocs : List Loc :=
  (List.finRange 32).map .z ++ [.field .FPCR, .pstate .DIT, .pstate .SSBS,
    .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDRRO_EL0]

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
