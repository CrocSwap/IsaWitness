/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairRetrySupply

public section
namespace IsaWitness.ModelIface.Step.Export.PairRetrySupply
export IsaWitness.Std.Translate.Proof
  (DataAbortWitness DataAbortEntryMem dataAbortEntryMem_mono translateData_fault_taken_with_mem
   storeHalf_with_mem readHalf_with_mem
   set2_alignedPairCross_with_post read2_alignedPairCross_with_post memSet2_pairAlignedCross_retry
   memRead2_pairAlignedCross_retry
   storePost_physFrame readPost_physFrame storePost_split_phys splitStore_prefixAbsorb_va)
end IsaWitness.ModelIface.Step.Export.PairRetrySupply
end
