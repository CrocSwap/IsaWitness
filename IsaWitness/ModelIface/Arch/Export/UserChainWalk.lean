/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainReadOnly

public section
namespace IsaWitness.ModelIface.Arch.Export.UserChainWalk
export IsaWitness.ModelIface.Arch.L3A.Chain
  (ChainLayout chainLayout_iff chain_reads chain_ok_page dataMemoryBacked_of_chain halves readOnly)
end IsaWitness.ModelIface.Arch.Export.UserChainWalk
end
