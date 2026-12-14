/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWarm64L2Shard01
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Projection.Internal.RowReplay

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Register ArmFull.Functions
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000
set_option linter.unusedVariables false
namespace IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
public section

#replay_table system_write [
  (IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts.seg2_part0,
    #[10, 5, 10, 5, 10, 5, 10, 5, 10, 11, 10, 50, 7, 7, 8, 6, 10, 5, 10, 5, 10, 11, 10, 50, 7, 7,
      8, 6, 10, 5, 10, 5, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50,
      7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7,
      8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6,
      10, 11, 10, 50, 7, 7, 8, 6, 10, 5, 10, 5, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7,
      8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6, 10, 11, 10, 50, 7, 7, 8, 6,
      10, 11, 10, 50, 7, 7, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 8, 6, 11, 10, 50, 7, 7, 11, 10,
      10, 50, 7, 9, 10, 7, 9, 8, 6, 10, 8, 6, 11, 10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9,
      8, 6, 10, 5, 10, 5, 10, 8, 6, 11, 10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 6, 10,
      8, 6, 11, 10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 6, 10, 8, 6, 11, 10, 50, 7, 7,
      11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 6, 10, 8, 6, 11, 10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10,
      7, 9, 8, 6, 10, 8, 6, 11, 10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 6, 10, 8, 6, 11,
      10, 50, 7, 7, 11, 10, 10, 50, 7, 9, 10, 7, 9, 8, 6, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10,
      5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 10, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10,
      5, 10, 50, 5, 9, 11, 10, 10, 5, 5, 9, 10, 10, 5, 10, 50, 5, 9])]


@[expose] def seg2_p0 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__720 ← (( do readReg MVFR1_EL1 ) : SailM (BitVec 64) )
  writeReg MVFR1_EL1 (Sail.BitVec.updateSubrange w__720 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__721 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__721 63 22
    0b000000000000000000000000000000000000000000#42)
  let w__723 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__722 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__722) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__723 : Bool)
  then
    (do
      let w__724 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__724 21 21 0#1))
  else
    (do
      let w__725 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__726 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__725 21 21 w__726))
  let w__727 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HDFGWTR2_EL2 (BitVec.update w__727 20 (Bit 0#1))
  let w__729 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__728 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__728) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__729 : Bool)
  then
    (do
      let w__730 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__730 19 19 0#1))
  else
    (do
      let w__731 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__732 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__731 19 19 w__732))
  let w__733 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__733 18 17 0b00#2)
  let w__735 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__734 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__734) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__735 : Bool)
  then
    (do
      let w__736 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__736 16 16 0#1))
  else
    (do
      let w__737 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__738 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__737 16 16 w__738))
  let w__740 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__739 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__739) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__740 : Bool)
  then
    (do
      let w__741 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__741 15 15 0#1))
  else
    (do
      let w__742 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__743 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__742 15 15 w__743))
  let w__745 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__744 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__744) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__745 : Bool)
  then
    (do
      let w__746 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__746 14 14 0#1))
  else
    (do
      let w__747 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__748 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__747 14 14 w__748))
  let w__750 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__749 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__749) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__750 : Bool)
  then
    (do
      let w__751 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__751 13 13 0#1))
  else
    (do
      let w__752 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__753 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__752 13 13 w__753))
  let w__755 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__754 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__754) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__755 : Bool)
  then
    (do
      let w__756 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__756 12 12 0#1))
  else
    (do
      let w__757 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__758 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__757 12 12 w__758))
  let w__760 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__759 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__759) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__760 : Bool)
  then
    (do
      let w__761 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__761 11 11 0#1))
  else
    (do
      let w__762 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__763 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__762 11 11 w__763))
  let w__765 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__764 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__764) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__765 : Bool)
  then
    (do
      let w__766 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__766 10 10 0#1))
  else
    (do
      let w__767 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__768 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__767 10 10 w__768))
  let w__770 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__769 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__769) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__770 : Bool)
  then
    (do
      let w__771 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__771 9 9 0#1))
  else
    (do
      let w__772 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__773 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__772 9 9 w__773))
  let w__775 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__774 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__774) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__775 : Bool)
  then
    (do
      let w__776 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__776 8 8 0#1))
  else
    (do
      let w__777 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__778 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__777 8 8 w__778))
  let w__780 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__779 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__779) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__780 : Bool)
  then
    (do
      let w__781 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__781 7 7 0#1))
  else
    (do
      let w__782 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__783 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__782 7 7 w__783))
  let w__784 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
  writeReg HDFGWTR2_EL2 (BitVec.update w__784 6 (Bit 0#1))
  let w__786 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__785 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__785) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__786 : Bool)
  then
    (do
      let w__787 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__787 5 5 0#1))
  else
    (do
      let w__788 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__789 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__788 5 5 w__789))
  let w__791 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__790 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__790) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__791 : Bool)
  then
    (do
      let w__792 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__792 4 4 0#1))
  else
    (do
      let w__793 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__794 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__793 4 4 w__794))
  let w__796 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__795 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__795) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__796 : Bool)
  then
    (do
      let w__797 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__797 3 3 0#1))
  else
    (do
      let w__798 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__799 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__798 3 3 w__799))
  let w__801 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__800 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__800) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__801 : Bool)
  then
    (do
      let w__802 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__802 2 2 0#1))
  else
    (do
      let w__803 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__804 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__803 2 2 w__804))
  let w__806 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__805 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__805) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__806 : Bool)
  then
    (do
      let w__807 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__807 1 1 0#1))
  else
    (do
      let w__808 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__809 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__808 1 1 w__809))
  let w__811 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__810 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__810) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__811 : Bool)
  then
    (do
      let w__812 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__812 0 0 0#1))
  else
    (do
      let w__813 ← (( do readReg HDFGWTR2_EL2 ) : SailM (BitVec 64) )
      let w__814 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg HDFGWTR2_EL2 (Sail.BitVec.updateSubrange w__813 0 0 w__814))
  let w__815 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
  writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__815 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__816 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
  writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__816 13 12 0b00#2)
  let w__820 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__817 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__817) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__819 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__819) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__820 : Bool)
  then
    (do
      let w__821 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__821 11 11 0#1))
  else
    (do
      let w__822 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__823 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__822 11 11 w__823))
  let w__827 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__824 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__824) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__826 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__826) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__827 : Bool)
  then
    (do
      let w__828 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__828 10 10 0#1))
  else
    (do
      let w__829 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__830 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__829 10 10 w__830))
  let w__831 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
  writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__831 9 6 0b0000#4)
  let w__835 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__832 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__832) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__834 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__834) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__835 : Bool)
  then
    (do
      let w__836 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__836 5 5 0#1))
  else
    (do
      let w__837 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__838 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__837 5 5 w__838))
  let w__842 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__839 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__839) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__841 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__841) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__842 : Bool)
  then
    (do
      let w__843 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__843 4 4 0#1))
  else
    (do
      let w__844 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__845 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__844 4 4 w__845))
  let w__849 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__846 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__846) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__848 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__848) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__849 : Bool)
  then
    (do
      let w__850 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__850 3 3 0#1))
  else
    (do
      let w__851 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__852 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__851 3 3 w__852))
  let w__856 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__853 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__853) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__855 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__855) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__856 : Bool)
  then
    (do
      let w__857 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__857 2 2 0#1))
  else
    (do
      let w__858 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__859 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__858 2 2 w__859))
  let w__863 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__860 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__860) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__862 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__862) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__863 : Bool)
  then
    (do
      let w__864 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__864 1 1 0#1))
  else
    (do
      let w__865 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__866 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__865 1 1 w__866))
  let w__870 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__867 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__867) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__869 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__869) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__870 : Bool)
  then
    (do
      let w__871 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__871 0 0 0#1))
  else
    (do
      let w__872 ← (( do readReg TCR2_EL1 ) : SailM (BitVec 64) )
      let w__873 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg TCR2_EL1 (Sail.BitVec.updateSubrange w__872 0 0 w__873))
  let w__874 ← (( do readReg ID_ISAR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR0_EL1 (Sail.BitVec.updateSubrange w__874 63 28
    0b000000000000000000000000000000000000#36)
  let w__875 ← (( do readReg ID_ISAR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR0_EL1 (Sail.BitVec.updateSubrange w__875 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__876 ← (( do readReg DCZID_EL0 ) : SailM (BitVec 64) )
  writeReg DCZID_EL0 (Sail.BitVec.updateSubrange w__876 63 5
    0b00000000000000000000000000000000000000000000000000000000000#59)
  let w__877 ← (( do readReg VSTTBR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTTBR_EL2 (Sail.BitVec.updateSubrange w__877 63 56 0b00000000#8)
  let w__878 ← (( do readReg VSTTBR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTTBR_EL2 (Sail.BitVec.updateSubrange w__878 4 3 0b00#2)
  let w__879 ← (( do readReg VSTTBR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTTBR_EL2 (Sail.BitVec.updateSubrange w__879 63 48 0b0000000000000000#16)
  let w__880 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (Sail.BitVec.updateSubrange w__880 63 7
    0b000000000000000000000000000000000000000000000000000000000#57)
  let w__881 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (Sail.BitVec.updateSubrange w__881 6 5 0b00#2)
  let w__882 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (BitVec.update w__882 4 (Bit 0#1))
  let w__883 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (Sail.BitVec.updateSubrange w__883 3 3 0#1)
  let w__884 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (BitVec.update w__884 2 (Bit 0#1))
  let w__885 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (Sail.BitVec.updateSubrange w__885 1 1 0#1)
  let w__886 ← (( do readReg TRFCR_EL2 ) : SailM (BitVec 64) )
  writeReg TRFCR_EL2 (Sail.BitVec.updateSubrange w__886 0 0 0#1)
  let w__887 ← (( do readReg CNTHP_CTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHP_CTL_EL2 (Sail.BitVec.updateSubrange w__887 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__888 ← (( do readReg CNTHVS_TVAL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHVS_TVAL_EL2 (Sail.BitVec.updateSubrange w__888 63 32
    0b00000000000000000000000000000000#32)
  let w__889 ← (( do readReg CNTHP_TVAL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHP_TVAL_EL2 (Sail.BitVec.updateSubrange w__889 63 32
    0b00000000000000000000000000000000#32)
  let w__890 ← (( do readReg DBGDTRTX_EL0 ) : SailM (BitVec 64) )
  writeReg DBGDTRTX_EL0 (Sail.BitVec.updateSubrange w__890 63 32
    0b00000000000000000000000000000000#32)
  let w__891 ← (( do readReg PMZR_EL0 ) : SailM (BitVec 64) )
  writeReg PMZR_EL0 (Sail.BitVec.updateSubrange w__891 63 33 0b0000000000000000000000000000000#31)
  let w__892 ← (( do readReg CNTHCTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHCTL_EL2 (Sail.BitVec.updateSubrange w__892 63 20
    0b00000000000000000000000000000000000000000000#44)
  let w__893 ← (( do readReg CNTHCTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHCTL_EL2 (Sail.BitVec.updateSubrange w__893 63 20
    0b00000000000000000000000000000000000000000000#44)
  k

theorem seg2_part0 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg2_p0 cold k) := by
  unfold seg2_p0
  system_write_replay

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg2Parts
