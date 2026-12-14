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

@[expose] def seg1_p2 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__544 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__543 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__543) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__544 : Bool)
  then
    (do
      let w__545 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__545 48 48 0#1))
  else
    (do
      let w__546 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__547 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__546 48 48 w__547))
  let w__549 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__548 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__548) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__549 : Bool)
  then
    (do
      let w__550 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__550 47 47 0#1))
  else
    (do
      let w__551 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__552 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__551 47 47 w__552))
  let w__553 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__553 46 (Bit 0#1))
  let w__555 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__554 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__554) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__555 : Bool)
  then
    (do
      let w__556 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__556 45 45 0#1))
  else
    (do
      let w__557 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__558 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__557 45 45 w__558))
  let w__560 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__559 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__559) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__560 : Bool)
  then
    (do
      let w__561 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__561 44 44 0#1))
  else
    (do
      let w__562 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__563 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__562 44 44 w__563))
  let w__565 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__564 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__564) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__565 : Bool)
  then
    (do
      let w__566 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__566 43 43 0#1))
  else
    (do
      let w__567 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__568 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__567 43 43 w__568))
  let w__569 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__569 42 (Bit 0#1))
  let w__571 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__570 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__570) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__571 : Bool)
  then
    (do
      let w__572 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__572 41 41 0#1))
  else
    (do
      let w__573 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
      let w__574 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__573 41 41 w__574))
  let w__575 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__575 40 (Bit 0#1))
  let w__576 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__576 39 39 0#1)
  let w__577 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__577 38 38 0#1)
  let w__578 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__578 37 37 0#1)
  let w__579 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__579 36 36 0#1)
  let w__580 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__580 35 35 0#1)
  let w__581 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__581 34 34 0#1)
  let w__582 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__582 33 33 0#1)
  let w__583 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__583 32 32 0#1)
  let w__584 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__584 31 31 0#1)
  let w__585 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__585 30 30 0#1)
  let w__586 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__586 29 29 0#1)
  let w__587 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__587 28 (Bit 0#1))
  let w__588 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__588 27 27 0#1)
  let w__589 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__589 26 25 0b00#2)
  let w__590 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__590 24 24 0#1)
  let w__591 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__591 23 23 0#1)
  let w__592 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__592 22 22 0#1)
  let w__593 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__593 21 (Bit 0#1))
  let w__594 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__594 20 20 0#1)
  let w__595 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__595 19 19 0#1)
  let w__596 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__596 18 (Bit 0#1))
  let w__597 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__597 17 17 0#1)
  let w__598 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__598 16 16 0#1)
  let w__599 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__599 15 14 0b00#2)
  let w__600 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__600 13 13 0#1)
  let w__601 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__601 12 12 0#1)
  let w__602 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__602 11 11 0#1)
  let w__603 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__603 10 9 0b00#2)
  let w__604 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__604 8 8 0#1)
  let w__605 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__605 7 7 0#1)
  let w__606 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__606 6 6 0#1)
  let w__607 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__607 5 5 0#1)
  let w__608 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__608 4 4 0#1)
  let w__609 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__609 3 3 0#1)
  let w__610 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (BitVec.update w__610 2 (Bit 0#1))
  let w__611 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__611 1 1 0#1)
  let w__612 ← (( do readReg HFGWTR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGWTR_EL2 (Sail.BitVec.updateSubrange w__612 0 0 0#1)
  let w__613 ← (( do readReg SMPRI_EL1 ) : SailM (BitVec 64) )
  writeReg SMPRI_EL1 (Sail.BitVec.updateSubrange w__613 63 4
    0b000000000000000000000000000000000000000000000000000000000000#60)
  let w__614 ← (( do readReg PMUSERENR_EL0 ) : SailM (BitVec 64) )
  writeReg PMUSERENR_EL0 (Sail.BitVec.updateSubrange w__614 63 7
    0b000000000000000000000000000000000000000000000000000000000#57)
  let w__615 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__615 63 7
    0b000000000000000000000000000000000000000000000000000000000#57)
  let w__617 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__616 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__616) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__617 : Bool)
  then
    (do
      let w__618 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__618 6 6 0#1))
  else
    (do
      let w__619 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__620 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__619 6 6 w__620))
  let w__622 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__621 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__621) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__622 : Bool)
  then
    (do
      let w__623 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__623 5 5 0#1))
  else
    (do
      let w__624 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__625 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__624 5 5 w__625))
  k

theorem seg1_part2 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg1_p2 cold k) := by
  unfold seg1_p2
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
