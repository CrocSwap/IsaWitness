/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncAlias
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncLeaf
public import IsaWitness.Cycle.Proof.L6.L3A.BackedAtCall
public import IsaWitness.Cycle.Proof.L6.L3A.NextFetchResidual

public section
namespace IsaWitness.Export.L6AsyncProjection
export IsaWitness.Cycle.Proof.L6.L3A
  (lastPhysical fold_lastPhysical async_projection_exact async_alias_value async_alias
   async_outside_range async_leaf reset_code_leaves reset_address backed_at_call
   next_fetch_residual)
end IsaWitness.Export.L6AsyncProjection
end
