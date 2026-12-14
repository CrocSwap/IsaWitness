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

@[expose] def seg3_p3 (cold : Bool) : SailM Bool := do
  let w__1381 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1380 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1380) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1381 : Bool)
  then
    (do
      let w__1382 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1382 15 15 0#1))
  else
    (do
      let w__1383 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1384 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1383 15 15 w__1384))
  let w__1386 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1385 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1385) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1386 : Bool)
  then
    (do
      let w__1387 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1387 14 14 0#1))
  else
    (do
      let w__1388 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1389 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1388 14 14 w__1389))
  let w__1390 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
  writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1390 13 12 0b00#2)
  let w__1392 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1391 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1391) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1392 : Bool)
  then
    (do
      let w__1393 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1393 11 11 0#1))
  else
    (do
      let w__1394 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1395 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1394 11 11 w__1395))
  let w__1397 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1396 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1396) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1397 : Bool)
  then
    (do
      let w__1398 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1398 10 10 0#1))
  else
    (do
      let w__1399 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1400 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1399 10 10 w__1400))
  let w__1402 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1401 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1401) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1402 : Bool)
  then
    (do
      let w__1403 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1403 9 9 0#1))
  else
    (do
      let w__1404 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1405 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1404 9 9 w__1405))
  let w__1407 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1406 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1406) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1407 : Bool)
  then
    (do
      let w__1408 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1408 8 8 0#1))
  else
    (do
      let w__1409 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1410 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1409 8 8 w__1410))
  let w__1412 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1411 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1411) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1412 : Bool)
  then
    (do
      let w__1413 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1413 7 7 0#1))
  else
    (do
      let w__1414 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1415 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1414 7 7 w__1415))
  let w__1417 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1416 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1416) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1417 : Bool)
  then
    (do
      let w__1418 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1418 6 6 0#1))
  else
    (do
      let w__1419 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1420 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1419 6 6 w__1420))
  let w__1422 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1421 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1421) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1422 : Bool)
  then
    (do
      let w__1423 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1423 5 5 0#1))
  else
    (do
      let w__1424 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1425 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1424 5 5 w__1425))
  let w__1427 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1426 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1426) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1427 : Bool)
  then
    (do
      let w__1428 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1428 4 4 0#1))
  else
    (do
      let w__1429 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1430 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1429 4 4 w__1430))
  let w__1432 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1431 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1431) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1432 : Bool)
  then
    (do
      let w__1433 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1433 3 3 0#1))
  else
    (do
      let w__1434 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1435 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1434 3 3 w__1435))
  let w__1437 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1436 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1436) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1437 : Bool)
  then
    (do
      let w__1438 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1438 2 2 0#1))
  else
    (do
      let w__1439 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1440 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1439 2 2 w__1440))
  let w__1442 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1441 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1441) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1442 : Bool)
  then
    (do
      let w__1443 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1443 1 1 0#1))
  else
    (do
      let w__1444 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1445 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1444 1 1 w__1445))
  let w__1447 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1446 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1446) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1447 : Bool)
  then
    (do
      let w__1448 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1448 0 0 0#1))
  else
    (do
      let w__1449 ← (( do readReg HCRX_EL2 ) : SailM (BitVec 64) )
      let w__1450 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HCRX_EL2 (Sail.BitVec.updateSubrange w__1449 0 0 w__1450))
  let w__1451 ← (( do readReg ICV_IGRPEN1_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_IGRPEN1_EL1 (Sail.BitVec.updateSubrange w__1451 63 1
    0b000000000000000000000000000000000000000000000000000000000000000#63)
  let w__1452 ← (( do readReg PMXEVCNTR_EL0 ) : SailM (BitVec 64) )
  writeReg PMXEVCNTR_EL0 (Sail.BitVec.updateSubrange w__1452 63 32
    0b00000000000000000000000000000000#32)
  let w__1453 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR2_EL2 (Sail.BitVec.updateSubrange w__1453 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__1455 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1454 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1454) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1455 : Bool)
  then
    (do
      let w__1456 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR2_EL2 (Sail.BitVec.updateSubrange w__1456 2 2 0#1))
  else
    (do
      let w__1457 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__1458 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR2_EL2 (Sail.BitVec.updateSubrange w__1457 2 2 w__1458))
  let w__1459 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR2_EL2 (BitVec.update w__1459 1 (Bit 0#1))
  let w__1461 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__1460 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__1460) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__1461 : Bool)
  then
    (do
      let w__1462 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR2_EL2 (Sail.BitVec.updateSubrange w__1462 0 0 0#1))
  else
    (do
      let w__1463 ← (( do readReg HFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__1464 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR2_EL2 (Sail.BitVec.updateSubrange w__1463 0 0 w__1464))
  (pure true)

theorem seg3_part3 (cold : Bool) :
    InScope (seg3_p3 cold) := by
  unfold seg3_p3
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg3Parts
