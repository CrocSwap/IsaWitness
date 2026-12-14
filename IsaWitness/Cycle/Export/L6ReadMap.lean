/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncReadMap
public import IsaWitness.Cycle.Proof.L6.L3A.ReadMapLoad
public import IsaWitness.Cycle.Proof.L6.L3A.ReadMapExec

public section
namespace IsaWitness.Export.L6ReadMap
export IsaWitness.Cycle.Proof.L6.L3A
  (ReadDescDisjoint ReadPAInjOn readPA_before read_map_taken read_map_call
   readPost_readMap memRead_readMap reachExec_readMap async_read_map)
end IsaWitness.Export.L6ReadMap
end
