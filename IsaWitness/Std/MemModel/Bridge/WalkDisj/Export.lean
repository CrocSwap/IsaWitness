/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Perm
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Disjoint
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.SwapExport

public section
/-!
# D2697 1c(ii) + D2702 1c(i) public export: stage-1 EL0 permission lemma, walk-write-read,
and classified/walk byte disjointness

* Part (a) (`Perm.lean`): with PIE and EL0 POE disabled, EL0-writable implies EL0-readable at
  stage 1, both at the `Translate` spec level and directly on Sail.
* Part (b) (`Disjoint.lean`): under `ReadDescDisj` (`D-READDESCDISJ`) plus `TakenInv` transport,
  every EL0 classified (`armCls`) data byte is disjoint from every byte of every EL0 translation
  walk descriptor read or leaf update (`coveredTTW_of_walkDisj`, `exec_val_ttw_of_walkDisj`).
* 1c(i) (`SwapDesc.lean`, `SwapExport.lean`): over the whole `__TopLevel` / `machineTop` cone
  (one hand lemma on `AArch64_MemSwapTableDesc` + generated closure over all 11,722 monadic
  functions), every valued `AK_ttw` write in a machine cycle either has a matching `AK_ttw` read
  at the exact same `(pa, n)` in the same log, or targets `GIC_BASE`
  (`machineTop_ttwWriteReadLog`, `machineTop_hwISA_ttwWriteReadOrGIC`,
  `machineTop_hwISA_ttwWriteRead`, `ttwWritesInWalk_of_ttwWriteRead`).
-/
namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
export IsaWitness.Std.MemModel.Bridge.WalkDisj
  (el0Perms_r_of_w vaOutOfRange_data_of_any reads_subset_read walkFrom_leaf_mem_reads
   update_addr_mem_reads translate_read_of_data_ok el0ReadPA_of_data_ok
   el0ReadPA_of_el0Write el0ReadPA_of_el0WritePA
   s1DirectBasePermissions_el0_r_of_w s1ComputePermissions_el0_r_of_w
   ReadDescDisj IsWalkByte IsEl0ReadByte IsEl0DataByte
   isEl0ReadByte_of_data isEl0ReadByte_of_writePA
   el0ReadByte_disj_walkByte el0DataByte_disj_walkByte el0WritePA_disj_walkByte
   isWalkByte_of_any_read isWalkByte_of_leafUpdate
   takenInv_reads_eq el0ReadPA_before_taken
   isEl0ReadByte_before isEl0DataByte_before isWalkByte_before
   el0ReadByte_disj_walkByte_taken el0DataByte_disj_walkByte_taken
   translate_memWrite_in_walkByte
   ClsTouchesEl0 ClsTouchesEl0Data clsTouchesEl0_of_data
   TTWWritesInWalk OnlyTTWUnclassified
   ttw_write_disj_touches coveredTTW_of_walkDisj exec_val_ttw_of_walkDisj
   TTWWriteRead TTWWriteReadOrGIC TTWWriteReadLog
   ttwWriteRead_of_noGIC ttwWritesInWalk_of_ttwWriteRead
   memSwapTableDesc_ttwWriteRead
   machineTop_ttwWriteReadLog hwISA_ttwWriteReadOrGIC
   machineTop_hwISA_ttwWriteReadOrGIC machineTop_hwISA_ttwWriteRead)
end IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
end
