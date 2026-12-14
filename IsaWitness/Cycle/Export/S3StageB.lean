/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.StageBQuick
public import IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
public import IsaWitness.Cycle.Proof.S3V2.StageBCfg357
public import IsaWitness.Cycle.Proof.S3V2.WritePState
public import IsaWitness.Cycle.Proof.S3V2.CfgScopeSX
public import IsaWitness.Cycle.Proof.S3V2.HintEsb
public import IsaWitness.Cycle.Proof.S3V2.El3TrapsGap
public import IsaWitness.Cycle.Proof.S3V2.EsbRunR
public import IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
public import IsaWitness.Cycle.Proof.S3V2.ZvaLeaf
public import IsaWitness.Cycle.Proof.S3V2.TimedWait

/-!
# [X] S3 V2 stage-B slice export (D899)

Exports discharged `S3V2Top` OPEN fields from `Cycle.Proof.S3V2.{StageBQuick, UserSysOtherGap}`
for `Release` consumption (C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Export.S3StageB
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.S3V2.StageBQuick
open IsaWitness.Cycle.Proof.S3V2.UserSysOtherGap
open IsaWitness.Cycle.Proof.S3V2.StageBCfg357
open IsaWitness.Cycle.Proof.S3V2.WritePState
open IsaWitness.Cycle.Proof.S3V2.CfgScopeSX
open IsaWitness.Cycle.Proof.S3V2.HintEsb
open IsaWitness.Cycle.Proof.S3V2.El3TrapsGap
open IsaWitness.Cycle.Proof.S3V2.EsbRunR
open IsaWitness.Cycle.Proof.S3V2.DcVaLeaves
open IsaWitness.Cycle.Proof.S3V2.ZvaLeaf
open IsaWitness.Cycle.Proof.S3V2.TimedWait

public section

theorem debugCalls_gap : S3V2F.debugCalls_gap :=
  debugCalls_gap_proved

theorem esbFacts_of_runR : S3V2F.esbFacts_of_runR :=
  esbFacts_of_runR_proved

theorem failDsbTransaction_gap {canon : InventoryWitnesses} :
    S3V2F.failDsbTransaction_gap canon :=
  failDsbTransaction_gap_proved

theorem sysCallsT_of_writePState {canon : InventoryWitnesses} :
    S3V2F.sysCallsT_of_writePState canon :=
  sysCallsT_of_writePState_proved

theorem userSysOtherCalls_gap [IsaWitness.ModelIface.ModelFacts.Kit.SysTableCore.Facts] :
    S3V2F.userSysOtherCalls_gap :=
  userSysOtherCalls_gap_proved

theorem cfgScope_of_gap {canon : InventoryWitnesses} :
    S3V2F.cfgScope_of_gap canon :=
  cfgScope_of_gap_proved

theorem sysRegCallsT357_of_closedPt {canon : InventoryWitnesses} :
    S3V2F.sysRegCallsT357_of_closedPt canon :=
  sysRegCallsT357_of_closedPt_proved

theorem sys_writePState_runOK2 [IsaWitness.ModelIface.Step.S3PStateWrite.Facts] :
    SysGen.S3V2F.sys_writePState_runOK2 :=
  sys_writePState_runOK2_proved

theorem cfgScope_sX [IsaWitness.ModelIface.Arch.S3ReachCfg.Facts] {canon : InventoryWitnesses} :
    S3V2F.cfgScope_sX canon :=
  cfgScope_sX_proved

theorem hintEsbCall_runOK2 [IsaWitness.ModelIface.Arch.S3Esb.Facts] :
    S3V2F.hintEsbCall_runOK2 :=
  hintEsbCall_runOK2_proved

theorem el3Traps_of_gapFp [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.el3Traps_of_gapFp :=
  el3Traps_of_gapFp_proved

theorem esbRunR_callArgs [IsaWitness.ModelIface.Step.S3ReachEsb.Facts]
    (hS4 : s4_fetchInstr_stmt) {canon : InventoryWitnesses} (hOk : EsbFormOk canon) :
    S3V2F.esbRunR_callArgs canon :=
  esbRunR_callArgs_proved hS4 hOk

theorem dcByVa_sysLeafOK [IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    (hS6 : s6_exceptionEntry_stmt) :
    DcVa.S3V2F.dcByVa_sysLeafOK :=
  dcByVa_sysLeafOK_proved hS6

theorem zva_sysLeafOK [IsaWitness.ModelIface.Step.S3DcVa.Facts]
    [IsaWitness.ModelIface.Step.S3Zva.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]
    (hS6 : s6_exceptionEntry_stmt) {canon : InventoryWitnesses}
    (hReachInv : S3V2F.reachExec_execInv canon) :
    DcVa.S3V2F.zva_sysLeafOK canon :=
  zva_sysLeafOK_proved hS6 hReachInv

theorem timedWait_runOK2_el3 [IsaWitness.ModelIface.Step.S3TimedWait.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts] :
    S3V2F.timedWait_runOK2_el3 :=
  timedWait_runOK2_el3_proved

end

end IsaWitness.Export.S3StageB
