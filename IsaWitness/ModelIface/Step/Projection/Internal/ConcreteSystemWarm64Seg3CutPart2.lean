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

@[expose] def seg3_p2 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__1280 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1279 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1279) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1280 : Bool)
  then
    (do
      let w__1281 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1281 43 43 0#1))
  else
    (do
      let w__1282 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1283 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1282 43 43 w__1283))
  let w__1285 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1284 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1284) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1285 : Bool)
  then
    (do
      let w__1286 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1286 42 42 0#1))
  else
    (do
      let w__1287 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1288 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1287 42 42 w__1288))
  let w__1290 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1289 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1289) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1290 : Bool)
  then
    (do
      let w__1291 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1291 41 41 0#1))
  else
    (do
      let w__1292 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1293 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1292 41 41 w__1293))
  let w__1295 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1294 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1294) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1295 : Bool)
  then
    (do
      let w__1296 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1296 40 40 0#1))
  else
    (do
      let w__1297 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
      let w__1298 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1297 40 40 w__1298))
  let w__1299 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1299 39 39 0#1)
  let w__1300 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1300 38 38 0#1)
  let w__1301 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1301 37 37 0#1)
  let w__1302 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1302 36 36 0#1)
  let w__1303 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1303 35 35 0#1)
  let w__1304 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1304 34 34 0#1)
  let w__1305 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1305 33 33 0#1)
  let w__1306 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1306 32 32 0#1)
  let w__1307 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1307 31 31 0#1)
  let w__1308 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1308 30 30 0#1)
  let w__1309 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1309 29 29 0#1)
  let w__1310 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1310 28 28 0#1)
  let w__1311 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1311 27 27 0#1)
  let w__1312 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1312 26 26 0#1)
  let w__1313 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1313 25 25 0#1)
  let w__1314 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1314 24 24 0#1)
  let w__1315 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1315 23 23 0#1)
  let w__1316 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1316 22 22 0#1)
  let w__1317 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1317 21 21 0#1)
  let w__1318 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1318 20 20 0#1)
  let w__1319 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1319 19 19 0#1)
  let w__1320 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1320 18 18 0#1)
  let w__1321 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1321 17 17 0#1)
  let w__1322 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1322 16 16 0#1)
  let w__1323 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1323 15 15 0#1)
  let w__1324 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1324 14 14 0#1)
  let w__1325 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1325 13 13 0#1)
  let w__1326 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1326 12 12 0#1)
  let w__1327 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1327 11 11 0#1)
  let w__1328 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1328 10 10 0#1)
  let w__1329 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1329 9 9 0#1)
  let w__1330 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1330 8 8 0#1)
  let w__1331 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1331 7 7 0#1)
  let w__1332 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1332 6 6 0#1)
  let w__1333 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1333 5 5 0#1)
  let w__1334 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1334 4 4 0#1)
  let w__1335 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1335 3 3 0#1)
  let w__1336 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1336 2 2 0#1)
  let w__1337 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1337 1 1 0#1)
  let w__1338 ← (( do readReg HFGRTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGRTR_EL2 (Sail.BitVec.updateSubrange w__1338 0 0 0#1)
  let w__1339 ← (( do readReg ID_DFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_DFR0_EL1 (Sail.BitVec.updateSubrange w__1339 63 32
    0b00000000000000000000000000000000#32)
  let w__1340 ← (( do readReg ID_DFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_DFR0_EL1 (Sail.BitVec.updateSubrange w__1340 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__1341 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1341 63 32 0b00000000000000000000000000000000#32)
  let w__1342 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1342 27 26 0b00#2)
  let w__1343 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1343 23 22 0b00#2)
  let w__1344 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1344 19 18 0b00#2)
  let w__1345 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1345 15 0 0b0000000000000000#16)
  let w__1346 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1346 63 32 0b00000000000000000000000000000000#32)
  let w__1347 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1347 29 21 0b000000000#9)
  let w__1348 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1348 19 14 0b000000#6)
  let w__1349 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (BitVec.update w__1349 13 (Bit 1#1))
  let w__1350 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (BitVec.update w__1350 11 (Bit 0#1))
  let w__1351 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (BitVec.update w__1351 9 (Bit 1#1))
  let w__1352 ← (( do readReg CPTR_EL2 ) : SailM (BitVec 64) )
  writeReg CPTR_EL2 (Sail.BitVec.updateSubrange w__1352 7 0 0b11111111#8)
  let w__1353 ← (( do readReg CLIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CLIDR_EL1 (Sail.BitVec.updateSubrange w__1353 63 47 0b00000000000000000#17)
  let w__1354 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
  writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1354 63 23
    0b00000000000000000000000000000000000000000#41)
  let w__1356 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1355 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1355) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1356 : Bool)
  then
    (do
      let w__1357 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1357 22 22 0#1))
  else
    (do
      let w__1358 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1359 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1358 22 22 w__1359))
  let w__1361 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1360 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1360) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1361 : Bool)
  then
    (do
      let w__1362 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1362 20 20 0#1))
  else
    (do
      let w__1363 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1364 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1363 20 20 w__1364))
  let w__1366 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1365 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1365) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1366 : Bool)
  then
    (do
      let w__1367 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1367 19 19 0#1))
  else
    (do
      let w__1368 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1369 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1368 19 19 w__1369))
  let w__1371 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1370 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1370) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1371 : Bool)
  then
    (do
      let w__1372 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1372 18 18 0#1))
  else
    (do
      let w__1373 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1374 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1373 18 18 w__1374))
  let w__1376 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1375 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1375) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1376 : Bool)
  then
    (do
      let w__1377 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1377 17 17 0#1))
  else
    (do
      let w__1378 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1379 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1378 17 17 w__1379))
  k

theorem seg3_part2 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg3_p2 cold k) := by
  unfold seg3_p2
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg3Parts
