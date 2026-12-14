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

@[expose] def seg1_p3 (cold : Bool) : SailM Bool := do
  let w__627 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__626 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__626) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__627 : Bool)
  then
    (do
      let w__628 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__628 4 4 0#1))
  else
    (do
      let w__629 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__630 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__629 4 4 w__630))
  let w__632 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__631 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__631) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__632 : Bool)
  then
    (do
      let w__633 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__633 3 3 0#1))
  else
    (do
      let w__634 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__635 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__634 3 3 w__635))
  let w__637 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__636 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__636) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__637 : Bool)
  then
    (do
      let w__638 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__638 2 2 0#1))
  else
    (do
      let w__639 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__640 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__639 2 2 w__640))
  let w__642 ← (( do
    if (((! cold) : Bool) : Bool)
    then
      (do
        let w__641 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__641) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__642 : Bool)
  then
    (do
      let w__643 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__643 1 1 0#1))
  else
    (do
      let w__644 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
      let w__645 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg SCTLR2_EL2 (Sail.BitVec.updateSubrange w__644 1 1 w__645))
  let w__646 ← (( do readReg SCTLR2_EL2 ) : SailM (BitVec 64) )
  writeReg SCTLR2_EL2 (BitVec.update w__646 0 (Bit 0#1))
  let w__647 ← (( do readReg PMOVSSET_EL0 ) : SailM (BitVec 64) )
  writeReg PMOVSSET_EL0 (Sail.BitVec.updateSubrange w__647 63 33
    0b0000000000000000000000000000000#31)
  let w__648 ← (( do readReg PMOVSSET_EL0 ) : SailM (BitVec 64) )
  writeReg PMOVSSET_EL0 (BitVec.update w__648 32 (Bit 0#1))
  let w__649 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__649 63 (Bit 0#1))
  let w__650 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__650 61 61 0#1)
  let w__651 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__651 60 (Bit 0#1))
  let w__652 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__652 58 54 0b00000#5)
  let w__653 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__653 52 (Bit 0#1))
  let w__654 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__654 50 45 0b000000#6)
  let w__655 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__655 42 (Bit 0#1))
  let w__656 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__656 39 38 0b00#2)
  let w__657 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__657 35 32 0b0000#4)
  let w__658 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__658 29 28 0b11#2)
  let w__659 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__659 26 (Bit 0#1))
  let w__660 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__660 24 (Bit 0#1))
  let w__661 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__661 23 (Bit 1#1))
  let w__662 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__662 20 (Bit 0#1))
  let w__663 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__663 18 (Bit 1#1))
  let w__664 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__664 17 (Bit 0#1))
  let w__665 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (BitVec.update w__665 16 (Bit 1#1))
  let w__666 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__666 15 14 0b00#2)
  let w__667 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__667 12 12 0#1)
  let w__668 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__668 10 7 0b0000#4)
  let w__669 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__669 5 4 0b11#2)
  let w__670 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__670 2 2 0#1)
  let w__671 ← (( do readReg SCTLR_EL3 ) : SailM (BitVec 64) )
  writeReg SCTLR_EL3 (Sail.BitVec.updateSubrange w__671 0 0 0#1)
  let w__672 ← (( do readReg VBAR_EL1 ) : SailM (BitVec 64) )
  writeReg VBAR_EL1 (Sail.BitVec.updateSubrange w__672 10 0 0b00000000000#11)
  let w__673 ← (( do readReg CNTFRQ_EL0 ) : SailM (BitVec 64) )
  writeReg CNTFRQ_EL0 (Sail.BitVec.updateSubrange w__673 63 32
    0b00000000000000000000000000000000#32)
  let w__674 ← (( do readReg ICV_CTLR_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_CTLR_EL1 (Sail.BitVec.updateSubrange w__674 63 20
    0b00000000000000000000000000000000000000000000#44)
  let w__675 ← (( do readReg ICV_CTLR_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_CTLR_EL1 (Sail.BitVec.updateSubrange w__675 17 16 0b00#2)
  let w__676 ← (( do readReg ICV_CTLR_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_CTLR_EL1 (Sail.BitVec.updateSubrange w__676 7 2 0b000000#6)
  let w__677 ← (( do readReg MECID_A0_EL2 ) : SailM (BitVec 64) )
  writeReg MECID_A0_EL2 (Sail.BitVec.updateSubrange w__677 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__678 ← (( do readReg ICV_IAR1_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_IAR1_EL1 (Sail.BitVec.updateSubrange w__678 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__679 ← (( do readReg CPACR_EL1 ) : SailM (BitVec 64) )
  writeReg CPACR_EL1 (Sail.BitVec.updateSubrange w__679 63 30
    0b0000000000000000000000000000000000#34)
  let w__680 ← (( do readReg CPACR_EL1 ) : SailM (BitVec 64) )
  writeReg CPACR_EL1 (Sail.BitVec.updateSubrange w__680 27 26 0b00#2)
  let w__681 ← (( do readReg CPACR_EL1 ) : SailM (BitVec 64) )
  writeReg CPACR_EL1 (Sail.BitVec.updateSubrange w__681 23 22 0b00#2)
  let w__682 ← (( do readReg CPACR_EL1 ) : SailM (BitVec 64) )
  writeReg CPACR_EL1 (Sail.BitVec.updateSubrange w__682 19 18 0b00#2)
  let w__683 ← (( do readReg CPACR_EL1 ) : SailM (BitVec 64) )
  writeReg CPACR_EL1 (Sail.BitVec.updateSubrange w__683 15 0 0b0000000000000000#16)
  let w__684 ← (( do readReg DBGDTRRX_EL0 ) : SailM (BitVec 64) )
  writeReg DBGDTRRX_EL0 (Sail.BitVec.updateSubrange w__684 63 32
    0b00000000000000000000000000000000#32)
  let w__685 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (Sail.BitVec.updateSubrange w__685 63 34 0b000000000000000000000000000000#30)
  let w__686 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (BitVec.update w__686 32 (Bit 0#1))
  let w__687 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (Sail.BitVec.updateSubrange w__687 63 35 0b00000000000000000000000000000#29)
  let w__688 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (Sail.BitVec.updateSubrange w__688 27 26 0b00#2)
  let w__689 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (Sail.BitVec.updateSubrange w__689 19 14 0b000000#6)
  let w__690 ← (( do readReg SPSR_EL1 ) : SailM (BitVec 64) )
  writeReg SPSR_EL1 (BitVec.update w__690 5 (Bit 0#1))
  let w__691 ← (( do readReg FPEXC32_EL2 ) : SailM (BitVec 64) )
  writeReg FPEXC32_EL2 (Sail.BitVec.updateSubrange w__691 63 32
    0b00000000000000000000000000000000#32)
  let w__692 ← (( do readReg FPEXC32_EL2 ) : SailM (BitVec 64) )
  writeReg FPEXC32_EL2 (Sail.BitVec.updateSubrange w__692 25 11 0b000000000000000#15)
  let w__693 ← (( do readReg FPEXC32_EL2 ) : SailM (BitVec 64) )
  writeReg FPEXC32_EL2 (Sail.BitVec.updateSubrange w__693 6 5 0b00#2)
  let w__694 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__694 63 36 0b0000000000000000000000000000#28)
  if (cold : Bool)
  then
    (do
      let w__695 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
      writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__695 35 35 0#1))
  else (pure (()))
  let w__696 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (BitVec.update w__696 33 (Bit 0#1))
  let w__700 ← (( do
    if ((← do
         if (((! cold) : Bool) : Bool)
         then
           (do
             let w__697 ← (( do (HaveEL EL2) ) : SailM Bool )
             (pure (((! w__697) : Bool))))
         else (pure false)) : Bool)
    then
      (do
        let w__699 ← (( do (HaveEL EL3) ) : SailM Bool )
        (pure (((! w__699) : Bool))))
    else (pure false) ) : SailM Bool )
  if (w__700 : Bool)
  then
    (do
      let w__701 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
      writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__701 32 32 0#1))
  else
    (do
      let w__702 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
      let w__703 ← (( do (__UNKNOWN_bits 1) ) : SailM (BitVec 1) )
      writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__702 32 32 w__703))
  let w__704 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (BitVec.update w__704 28 (Bit 0#1))
  let w__705 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__705 25 24 0b00#2)
  let w__706 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (BitVec.update w__706 20 (Bit 0#1))
  let w__707 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__707 18 16 0b000#3)
  let w__708 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__708 11 7 0b00000#5)
  let w__709 ← (( do readReg MDSCR_EL1 ) : SailM (BitVec 64) )
  writeReg MDSCR_EL1 (Sail.BitVec.updateSubrange w__709 5 1 0b00000#5)
  let w__710 ← (( do readReg SPSR_fiq ) : SailM (BitVec 64) )
  writeReg SPSR_fiq (Sail.BitVec.updateSubrange w__710 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__711 ← (( do readReg SPSR_fiq ) : SailM (BitVec 64) )
  writeReg SPSR_fiq (Sail.BitVec.updateSubrange w__711 63 32 0b00000000000000000000000000000000#32)
  let w__712 ← (( do readReg MECID_P0_EL2 ) : SailM (BitVec 64) )
  writeReg MECID_P0_EL2 (Sail.BitVec.updateSubrange w__712 63 16
    0b000000000000000000000000000000000000000000000000#48)
  let w__713 ← (( do readReg GPCCR_EL3 ) : SailM (BitVec 64) )
  writeReg GPCCR_EL3 (Sail.BitVec.updateSubrange w__713 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__714 ← (( do readReg GPCCR_EL3 ) : SailM (BitVec 64) )
  writeReg GPCCR_EL3 (Sail.BitVec.updateSubrange w__714 19 18 0b00#2)
  let w__715 ← (( do readReg GPCCR_EL3 ) : SailM (BitVec 64) )
  writeReg GPCCR_EL3 (Sail.BitVec.updateSubrange w__715 16 16 0#1)
  let w__716 ← (( do readReg GPCCR_EL3 ) : SailM (BitVec 64) )
  writeReg GPCCR_EL3 (Sail.BitVec.updateSubrange w__716 7 3 0b00000#5)
  let w__717 ← (( do readReg ID_PFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_PFR0_EL1 (Sail.BitVec.updateSubrange w__717 63 32
    0b00000000000000000000000000000000#32)
  let w__718 ← (( do readReg ID_PFR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_PFR0_EL1 (Sail.BitVec.updateSubrange w__718 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__719 ← (( do readReg MVFR1_EL1 ) : SailM (BitVec 64) )
  writeReg MVFR1_EL1 (Sail.BitVec.updateSubrange w__719 63 32 0b00000000000000000000000000000000#32)
  (pure true)

theorem seg1_part3 (cold : Bool) :
    InScope (seg1_p3 cold) := by
  unfold seg1_p3
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
