/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard05
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard06
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L1Shard07
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Register ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
namespace IsaWitness.Std.UserView.ConcreteSystemWrite.Seg3Parts
public section

@[expose] def seg3_p0 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__1094 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1093 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1093) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1094 : Bool)
  then
    (do
      let w__1095 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1095 14 14 0#1))
  else
    (do
      let w__1096 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1097 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1096 14 14 w__1097))
  let w__1099 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1098 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1098) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1099 : Bool)
  then
    (do
      let w__1100 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1100 13 13 0#1))
  else
    (do
      let w__1101 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1102 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1101 13 13 w__1102))
  let w__1104 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1103 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1103) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1104 : Bool)
  then
    (do
      let w__1105 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1105 12 12 0#1))
  else
    (do
      let w__1106 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1107 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1106 12 12 w__1107))
  let w__1109 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1108 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1108) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1109 : Bool)
  then
    (do
      let w__1110 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1110 11 11 0#1))
  else
    (do
      let w__1111 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1112 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1111 11 11 w__1112))
  let w__1114 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1113 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1113) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1114 : Bool)
  then
    (do
      let w__1115 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1115 10 10 0#1))
  else
    (do
      let w__1116 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1117 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1116 10 10 w__1117))
  let w__1119 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1118 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1118) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1119 : Bool)
  then
    (do
      let w__1120 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1120 9 9 0#1))
  else
    (do
      let w__1121 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1122 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1121 9 9 w__1122))
  let w__1124 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1123 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1123) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1124 : Bool)
  then
    (do
      let w__1125 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1125 8 8 0#1))
  else
    (do
      let w__1126 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1127 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1126 8 8 w__1127))
  let w__1129 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1128 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1128) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1129 : Bool)
  then
    (do
      let w__1130 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1130 7 7 0#1))
  else
    (do
      let w__1131 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1132 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1131 7 7 w__1132))
  let w__1134 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1133 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1133) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1134 : Bool)
  then
    (do
      let w__1135 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1135 6 6 0#1))
  else
    (do
      let w__1136 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1137 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1136 6 6 w__1137))
  let w__1139 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1138 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1138) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1139 : Bool)
  then
    (do
      let w__1140 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1140 5 5 0#1))
  else
    (do
      let w__1141 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1142 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1141 5 5 w__1142))
  let w__1144 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1143 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1143) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1144 : Bool)
  then
    (do
      let w__1145 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1145 4 4 0#1))
  else
    (do
      let w__1146 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1147 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1146 4 4 w__1147))
  let w__1149 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1148 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1148) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1149 : Bool)
  then
    (do
      let w__1150 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1150 3 3 0#1))
  else
    (do
      let w__1151 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1152 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1151 3 3 w__1152))
  let w__1154 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1153 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1153) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1154 : Bool)
  then
    (do
      let w__1155 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1155 2 2 0#1))
  else
    (do
      let w__1156 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1157 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1156 2 2 w__1157))
  let w__1159 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1158 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1158) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1159 : Bool)
  then
    (do
      let w__1160 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1160 1 1 0#1))
  else
    (do
      let w__1161 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1162 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1161 1 1 w__1162))
  let w__1164 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1163 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1163) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1164 : Bool)
  then
    (do
      let w__1165 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1165 0 0 0#1))
  else
    (do
      let w__1166 ← (( do readReg HDFGRTR2_EL2 ) : SailM (BitVec 64) )
      let w__1167 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGRTR2_EL2 (Sail.BitVec.updateSubrange w__1166 0 0 w__1167))
  let w__1168 ← (( do readReg DBGPRCR_EL1 ) : SailM (BitVec 64) )
  writeReg DBGPRCR_EL1 (Sail.BitVec.updateSubrange w__1168 63 1
    0b000000000000000000000000000000000000000000000000000000000000000#63)
  let w__1169 ← (( do readReg PMCNTENCLR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCNTENCLR_EL0 (Sail.BitVec.updateSubrange w__1169 63 33
    0b0000000000000000000000000000000#31)
  let w__1170 ← (( do readReg PMCNTENCLR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCNTENCLR_EL0 (BitVec.update w__1170 32 (Bit 0#1))
  let w__1171 ← (( do (SDER32_EL3_read ()) ) : SailM (BitVec 64) )
  (SDER32_EL3_write
    (Mk_SDER32_EL3_Type
      (set_slice 62 w__1171 2 0b00000000000000000000000000000000000000000000000000000000000000#62)))
  let w__1172 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
  writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__1172 62 48 0b000000000000000#15)
  let w__1173 ← (( do readReg HPFAR_EL2 ) : SailM (BitVec 64) )
  writeReg HPFAR_EL2 (Sail.BitVec.updateSubrange w__1173 3 0 0b0000#4)
  let w__1174 ← (( do readReg VMPIDR_EL2 ) : SailM (BitVec 64) )
  writeReg VMPIDR_EL2 (Sail.BitVec.updateSubrange w__1174 63 40 0b000000000000000000000000#24)
  let w__1175 ← (( do readReg VMPIDR_EL2 ) : SailM (BitVec 64) )
  writeReg VMPIDR_EL2 (BitVec.update w__1175 31 (Bit 1#1))
  let w__1176 ← (( do readReg VMPIDR_EL2 ) : SailM (BitVec 64) )
  writeReg VMPIDR_EL2 (Sail.BitVec.updateSubrange w__1176 29 25 0b00000#5)
  k

theorem seg3_part0 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg3_p0 cold k) := by
  unfold seg3_p0
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg3Parts
