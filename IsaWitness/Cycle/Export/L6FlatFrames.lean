/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.LoadFrame
public import IsaWitness.Cycle.Proof.L6.L3A.DescInjAtExec

public section
namespace IsaWitness.Export.L6FlatFrames
export IsaWitness.Cycle.Proof.L6.L3A
  (rawWalk_reads rawWalk_update el0WritePA_before inj_of_taken inj_at_call
   desc_of_update readPost_frame memRead_frame reachExec_update reachExec_descDisjoint
   reachExec_inj)
end IsaWitness.Export.L6FlatFrames
end
