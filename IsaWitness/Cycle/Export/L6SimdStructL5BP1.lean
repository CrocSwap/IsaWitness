/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.S3ProjAgree
public import IsaWitness.Cycle.Proof.L6.L5B.S3ProjQuietRun
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorQuietWrites
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorQuietSets
public import IsaWitness.Cycle.Proof.L6.L5B.ErrorOrderAuto
public import IsaWitness.Cycle.Proof.L6.L5B.StructureStoreOrder
public import IsaWitness.Cycle.Proof.L6.L5B.StructureStoreEncodings
public import IsaWitness.Cycle.Proof.L6.L5B.StructureStoreProps

/-!
# [X] L6 Lane L5B PR1 (`M3`) exports (D1124)

Exports `S3ProjAgree`, `S3ProjQuietRun` (PreGuard), `ErrorQuietWrites`, `ErrorQuietSets`,
`ErrorOrderAuto`, `StructureStoreOrder`, `StructureStoreEncodings`, and `StructureStoreProps`.
-/

namespace IsaWitness.Export.L6SimdStructL5BP1
open IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L5B (
  projRegs_of_agree
  ExecInvP execInvP_start projRegs_of_execInvP prog_runOK_projQuiet viewQuietTS_mono
  errorQuiet_of_writes prog_errorQuiet_sets prog_errorOrder_sets prog_disjoint_writes_sets
  errorOrder_fpTrap errorOrder_checkEL3 errorOrder_checkCptr errorOrder_checkFpen
  errorOrder_enterStreamingTrap errorOrder_streamingTrap errorOrder_checkStreaming
  errorOrder_checkAdvSimd errorOrder_structureBaseProg errorOrder_speSIMDFPTail
  errorOrder_storeTripleLoop errorOrder_eodW errorOrder_btiDecodePrefix
  formsStructureStores formsStructureStores_disjoint_loads
  clearTop_st1Mult clearTop_st2Mult clearTop_st3Mult clearTop_st4Mult
  clearTop_st1MultPost clearTop_st2MultPost clearTop_st3MultPost clearTop_st4MultPost
  clearTop_st1Lane clearTop_st2Lane clearTop_st3Lane clearTop_st4Lane
  clearTop_st1LanePost clearTop_st2LanePost clearTop_st3LanePost clearTop_st4LanePost
  loadBit_st1Mult loadBit_st2Mult loadBit_st3Mult loadBit_st4Mult
  loadBit_st1MultPost loadBit_st2MultPost loadBit_st3MultPost loadBit_st4MultPost
  loadBit_st1Lane loadBit_st2Lane loadBit_st3Lane loadBit_st4Lane
  loadBit_st1LanePost loadBit_st2LanePost loadBit_st3LanePost loadBit_st4LanePost
)
end

end IsaWitness.Export.L6SimdStructL5BP1
