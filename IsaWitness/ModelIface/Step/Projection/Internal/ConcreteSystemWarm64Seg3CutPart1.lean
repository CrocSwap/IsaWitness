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

@[expose] def seg3_p1 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__1177 ← (( do readReg ID_AA64MMFR3_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64MMFR3_EL1 (Sail.BitVec.updateSubrange w__1177 51 48 0b0000#4)
  let w__1178 ← (( do readReg ICH_VTR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_VTR_EL2 (Sail.BitVec.updateSubrange w__1178 63 32
    0b00000000000000000000000000000000#32)
  let w__1179 ← (( do readReg ICH_VTR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_VTR_EL2 (Sail.BitVec.updateSubrange w__1179 17 5 0b0000000000000#13)
  let w__1180 ← (( do readReg ID_PFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_PFR1_EL1 (Sail.BitVec.updateSubrange w__1180 63 32
    0b00000000000000000000000000000000#32)
  let w__1181 ← (( do readReg ID_PFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_PFR1_EL1 (Sail.BitVec.updateSubrange w__1181 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1182 ← (( do readReg MDSELR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSELR_EL1 (Sail.BitVec.updateSubrange w__1182 63 6
    0b0000000000000000000000000000000000000000000000000000000000#58)
  let w__1183 ← (( do readReg MDSELR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSELR_EL1 (Sail.BitVec.updateSubrange w__1183 3 0 0b0000#4)
  let w__1184 ← (( do readReg ICV_EOIR0_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_EOIR0_EL1 (Sail.BitVec.updateSubrange w__1184 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__1185 ← (( do readReg ID_DFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_DFR1_EL1 (Sail.BitVec.updateSubrange w__1185 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__1186 ← (( do readReg ID_DFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_DFR1_EL1 (Sail.BitVec.updateSubrange w__1186 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1187 ← (( do readReg VBAR_EL3 ) : SailM (BitVec 64) )
  writeReg VBAR_EL3 (Sail.BitVec.updateSubrange w__1187 10 0 0b00000000000#11)
  let w__1188 ← (( do readReg ID_AFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AFR0_EL1 (Sail.BitVec.updateSubrange w__1188 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__1189 ← (( do readReg ID_AFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AFR0_EL1 (Sail.BitVec.updateSubrange w__1189 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1190 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1190 63 44 0b00000000000000000000#20)
  let w__1192 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1191 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1191) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1192 : Bool)
  then
    (do
      let w__1193 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
      writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1193 43 43 0#1))
  else
    (do
      let w__1194 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
      let w__1195 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1194 43 43 w__1195))
  let w__1196 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (BitVec.update w__1196 42 (Bit 0#1))
  let w__1197 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1197 39 37 0b000#3)
  let w__1198 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1198 35 32 0b0000#4)
  let w__1200 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1199 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1199) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1200 : Bool)
  then
    (do
      let w__1201 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
      writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1201 31 30 0b00#2))
  else
    (do
      let w__1202 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
      let w__1203 ← (( do (__UNKNOWN_bits 2) ) : SailM (BitVec 2) )
      writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1202 31 30 w__1203))
  if (cold : Bool)
  then
    (do
      let w__1204 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
      writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1204 28 28 1#1))
  else (pure (()))
  let w__1205 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1205 25 24 0b00#2)
  let w__1206 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1206 23 23 0#1)
  let w__1207 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1207 22 20 0b000#3)
  let w__1208 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (BitVec.update w__1208 18 (Bit 0#1))
  let w__1209 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (Sail.BitVec.updateSubrange w__1209 17 17 0#1)
  let w__1210 ← (( do readReg MDCR_EL2 ) : SailM (BitVec 64) )
  writeReg MDCR_EL2 (BitVec.update w__1210 16 (Bit 0#1))
  let w__1211 ← (( do readReg CNTKCTL_EL1 ) : SailM (BitVec 64) )
  writeReg CNTKCTL_EL1 (Sail.BitVec.updateSubrange w__1211 63 18
    0b0000000000000000000000000000000000000000000000#46)
  let w__1212 ← (( do readReg CNTKCTL_EL1 ) : SailM (BitVec 64) )
  writeReg CNTKCTL_EL1 (Sail.BitVec.updateSubrange w__1212 16 10 0b0000000#7)
  let w__1213 ← (( do readReg LORN_EL1 ) : SailM (BitVec 64) )
  writeReg LORN_EL1 (Sail.BitVec.updateSubrange w__1213 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__1214 ← (( do readReg ICV_IGRPEN0_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_IGRPEN0_EL1 (Sail.BitVec.updateSubrange w__1214 63 1
    0b000000000000000000000000000000000000000000000000000000000000000#63)
  let w__1215 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (Sail.BitVec.updateSubrange w__1215 63 34 0b000000000000000000000000000000#30)
  let w__1216 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (BitVec.update w__1216 32 (Bit 0#1))
  let w__1217 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (Sail.BitVec.updateSubrange w__1217 63 35 0b00000000000000000000000000000#29)
  let w__1218 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (Sail.BitVec.updateSubrange w__1218 27 26 0b00#2)
  let w__1219 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (Sail.BitVec.updateSubrange w__1219 19 14 0b000000#6)
  let w__1220 ← (( do readReg SPSR_EL3 ) : SailM (BitVec 64) )
  writeReg SPSR_EL3 (BitVec.update w__1220 5 (Bit 0#1))
  let w__1221 ← (( do readReg CCSIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CCSIDR_EL1 (Sail.BitVec.updateSubrange w__1221 63 56 0b00000000#8)
  let w__1222 ← (( do readReg CCSIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CCSIDR_EL1 (Sail.BitVec.updateSubrange w__1222 31 24 0b00000000#8)
  let w__1223 ← (( do readReg CCSIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CCSIDR_EL1 (Sail.BitVec.updateSubrange w__1223 63 32
    0b00000000000000000000000000000000#32)
  let w__1224 ← (( do readReg CCSIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CCSIDR_EL1 (Sail.BitVec.updateSubrange w__1224 31 28 0b0000#4)
  let w__1225 ← (( do readReg VMECID_P_EL2 ) : SailM (BitVec 64) )
  writeReg VMECID_P_EL2 (Sail.BitVec.updateSubrange w__1225 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__1226 ← (( do readReg OSECCR_EL1 ) : SailM (BitVec 64) )
  writeReg OSECCR_EL1 (Sail.BitVec.updateSubrange w__1226 63 32
    0b00000000000000000000000000000000#32)
  let w__1227 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (Sail.BitVec.updateSubrange w__1227 63 32
    0b00000000000000000000000000000000#32)
  let w__1228 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (BitVec.update w__1228 29 (Bit 0#1))
  let w__1229 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (Sail.BitVec.updateSubrange w__1229 24 8 0b00000000000000000#17)
  let w__1230 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (BitVec.update w__1230 5 (Bit 0#1))
  let w__1231 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (BitVec.update w__1231 0 (Bit 0#1))
  let w__1232 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (Sail.BitVec.updateSubrange w__1232 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__1233 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (BitVec.update w__1233 5 (Bit 0#1))
  let w__1234 ← (( do readReg DBGVCR32_EL2 ) : SailM (BitVec 64) )
  writeReg DBGVCR32_EL2 (BitVec.update w__1234 0 (Bit 0#1))
  let w__1235 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1235 63 63 0#1)
  let w__1236 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1236 62 62 0#1)
  let w__1237 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1237 61 61 0#1)
  let w__1238 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1238 60 60 0#1)
  let w__1239 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1239 59 59 0#1)
  let w__1240 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1240 58 58 0#1)
  let w__1241 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1241 57 57 0#1)
  let w__1242 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1242 56 56 0#1)
  let w__1243 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1243 55 55 0#1)
  let w__1244 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1244 54 54 0#1)
  let w__1245 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1245 53 53 0#1)
  let w__1246 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1246 52 52 0#1)
  let w__1247 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (BitVec.update w__1247 51 (Bit 0#1))
  let w__1248 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1248 50 50 0#1)
  let w__1250 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1249 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1249) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1250 : Bool)
  then
    (do
      let w__1251 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1251 49 49 0#1))
  else
    (do
      let w__1252 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1253 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1252 49 49 w__1253))
  let w__1255 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1254 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1254) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1255 : Bool)
  then
    (do
      let w__1256 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1256 48 48 0#1))
  else
    (do
      let w__1257 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1258 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1257 48 48 w__1258))
  let w__1260 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1259 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1259) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1260 : Bool)
  then
    (do
      let w__1261 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1261 47 47 0#1))
  else
    (do
      let w__1262 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1263 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1262 47 47 w__1263))
  let w__1265 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1264 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1264) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1265 : Bool)
  then
    (do
      let w__1266 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1266 46 46 0#1))
  else
    (do
      let w__1267 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1268 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1267 46 46 w__1268))
  let w__1270 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1269 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1269) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1270 : Bool)
  then
    (do
      let w__1271 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1271 45 45 0#1))
  else
    (do
      let w__1272 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1273 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1272 45 45 w__1273))
  let w__1275 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1274 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1274) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1275 : Bool)
  then
    (do
      let w__1276 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1276 44 44 0#1))
  else
    (do
      let w__1277 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1278 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1277 44 44 w__1278))
  k

theorem seg3_part1 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg3_p1 cold k) := by
  unfold seg3_p1
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg3Parts
