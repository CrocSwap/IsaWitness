/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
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
namespace IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
public section

@[expose] def seg1_p1 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__455 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__455 4 4 0#1)
  let w__456 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__456 3 3 0#1)
  let w__457 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__457 2 2 0#1)
  let w__458 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__458 1 1 0#1)
  let w__459 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__459 0 0 0#1)
  let w__460 ← (( do readReg CSSELR_EL1 ) : SailM (BitVec 64) )
  writeReg CSSELR_EL1 (Sail.BitVec.updateSubrange w__460 63 5
    0b00000000000000000000000000000000000000000000000000000000000#59)
  let w__461 ← (( do readReg ICV_RPR_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_RPR_EL1 (Sail.BitVec.updateSubrange w__461 62 8
    0b0000000000000000000000000000000000000000000000000000000#55)
  let w__462 ← (( do readReg PFAR_EL2 ) : SailM (BitVec 64) )
  writeReg PFAR_EL2 (Sail.BitVec.updateSubrange w__462 61 56 0b000000#6)
  let w__463 ← (( do readReg ICV_PMR_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_PMR_EL1 (Sail.BitVec.updateSubrange w__463 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__464 ← (( do readReg MFAR_EL3 ) : SailM (BitVec 64) )
  writeReg MFAR_EL3 (Sail.BitVec.updateSubrange w__464 61 56 0b000000#6)
  let w__465 ← (( do readReg MFAR_EL3 ) : SailM (BitVec 64) )
  writeReg MFAR_EL3 (Sail.BitVec.updateSubrange w__465 11 0 0b000000000000#12)
  let w__466 ← (( do readReg MFAR_EL3 ) : SailM (BitVec 64) )
  writeReg MFAR_EL3 (Sail.BitVec.updateSubrange w__466 61 56 0b000000#6)
  let w__467 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (Sail.BitVec.updateSubrange w__467 63 34 0b000000000000000000000000000000#30)
  let w__468 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (BitVec.update w__468 32 (Bit 0#1))
  let w__469 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (Sail.BitVec.updateSubrange w__469 63 35 0b00000000000000000000000000000#29)
  let w__470 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (Sail.BitVec.updateSubrange w__470 27 26 0b00#2)
  let w__471 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (Sail.BitVec.updateSubrange w__471 19 14 0b000000#6)
  let w__472 ← (( do readReg SPSR_EL2 ) : SailM (BitVec 64) )
  writeReg SPSR_EL2 (BitVec.update w__472 5 (Bit 0#1))
  let w__473 ← (( do readReg TCR_EL1 ) : SailM (BitVec 64) )
  writeReg TCR_EL1 (Sail.BitVec.updateSubrange w__473 63 62 0b00#2)
  let w__474 ← (( do readReg TCR_EL1 ) : SailM (BitVec 64) )
  writeReg TCR_EL1 (BitVec.update w__474 35 (Bit 0#1))
  let w__475 ← (( do readReg TCR_EL1 ) : SailM (BitVec 64) )
  writeReg TCR_EL1 (BitVec.update w__475 6 (Bit 0#1))
  let w__476 ← (( do readReg ICV_HPPIR0_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_HPPIR0_EL1 (Sail.BitVec.updateSubrange w__476 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__477 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__477 63 7
    0b000000000000000000000000000000000000000000000000000000000#57)
  let w__481 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__478 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__478) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__480 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__480) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__481 : Bool)
  then
    (do
      let w__482 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__482 6 6 0#1))
  else
    (do
      let w__483 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      let w__484 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__483 6 6 w__484))
  let w__488 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__485 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__485) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__487 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__487) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__488 : Bool)
  then
    (do
      let w__489 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__489 5 5 0#1))
  else
    (do
      let w__490 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      let w__491 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__490 5 5 w__491))
  let w__495 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__492 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__492) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__494 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__494) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__495 : Bool)
  then
    (do
      let w__496 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__496 4 4 0#1))
  else
    (do
      let w__497 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      let w__498 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__497 4 4 w__498))
  let w__502 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__499 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__499) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__501 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__501) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__502 : Bool)
  then
    (do
      let w__503 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__503 3 3 0#1))
  else
    (do
      let w__504 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      let w__505 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__504 3 3 w__505))
  let w__509 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__506 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__506) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__508 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__508) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__509 : Bool)
  then
    (do
      let w__510 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__510 2 2 0#1))
  else
    (do
      let w__511 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
      let w__512 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__511 2 2 w__512))
  let w__513 ← (( do readReg SCTLR2_EL1 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL1 (Sail.BitVec.updateSubrange w__513 1 0 0b00#2)
  let w__514 ← (( do readReg ICV_BPR0_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_BPR0_EL1 (Sail.BitVec.updateSubrange w__514 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__515 ← (( do readReg ISR_EL1 ) : SailM (BitVec 64) )
  writeReg ISR_EL1 (Sail.BitVec.updateSubrange w__515 63 11
    0b00000000000000000000000000000000000000000000000000000#53)
  let w__516 ← (( do readReg ISR_EL1 ) : SailM (BitVec 64) )
  writeReg ISR_EL1 (Sail.BitVec.updateSubrange w__516 5 0 0b000000#6)
  let w__517 ← (( do readReg ID_ISAR3_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR3_EL1 (Sail.BitVec.updateSubrange w__517 63 32
    0b00000000000000000000000000000000#32)
  let w__518 ← (( do readReg ID_ISAR3_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR3_EL1 (Sail.BitVec.updateSubrange w__518 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__519 ← (( do readReg MECIDR_EL2 ) : SailM (BitVec 64) )
  writeReg MECIDR_EL2 (Sail.BitVec.updateSubrange w__519 63 4
    0b000000000000000000000000000000000000000000000000000000000000#60)
  let w__520 ← (( do readReg PMINTENSET_EL1 ) : SailM (BitVec 64) )
  writeReg PMINTENSET_EL1 (Sail.BitVec.updateSubrange w__520 63 33
    0b0000000000000000000000000000000#31)
  let w__521 ← (( do readReg PMINTENSET_EL1 ) : SailM (BitVec 64) )
  writeReg PMINTENSET_EL1 (BitVec.update w__521 32 (Bit 0#1))
  let w__522 ← (( do readReg SMIDR_EL1 ) : SailM (BitVec 64) )
  writeReg SMIDR_EL1 (Sail.BitVec.updateSubrange w__522 63 32 0b00000000000000000000000000000000#32)
  let w__523 ← (( do readReg SMIDR_EL1 ) : SailM (BitVec 64) )
  writeReg SMIDR_EL1 (Sail.BitVec.updateSubrange w__523 14 12 0b000#3)
  let w__524 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__524 63 63 0#1)
  let w__525 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__525 62 62 0#1)
  let w__526 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__526 61 61 0#1)
  let w__527 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__527 60 60 0#1)
  let w__528 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__528 59 59 0#1)
  let w__529 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__529 58 58 0#1)
  let w__530 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__530 57 57 0#1)
  let w__531 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__531 56 56 0#1)
  let w__532 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__532 55 55 0#1)
  let w__533 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__533 54 54 0#1)
  let w__534 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__534 53 53 0#1)
  let w__535 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__535 52 52 0#1)
  let w__536 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__536 51 (Bit 0#1))
  let w__537 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__537 50 50 0#1)
  let w__539 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__538 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__538) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__539 : Bool)
  then
    (do
      let w__540 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__540 49 49 0#1))
  else
    (do
      let w__541 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__542 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__541 49 49 w__542))
  k

theorem seg1_part1 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg1_p1 cold k) := by
  unfold seg1_p1
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
