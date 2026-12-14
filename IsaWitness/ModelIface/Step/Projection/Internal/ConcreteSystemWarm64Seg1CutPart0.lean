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

@[expose] def seg1_p0 (cold : Bool) (k : SailM Bool) : SailM Bool := do
  let w__354 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__354 21 21 0#1)
  let w__355 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__355 20 20 0#1)
  let w__356 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__356 19 19 0#1)
  let w__357 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__357 18 18 0#1)
  let w__358 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__358 17 17 0#1)
  let w__359 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__359 16 16 0#1)
  let w__360 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__360 15 15 0#1)
  let w__361 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__361 14 14 0#1)
  let w__362 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__362 13 13 0#1)
  let w__363 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__363 12 12 0#1)
  let w__364 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__364 11 11 0#1)
  let w__365 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__365 10 10 0#1)
  let w__366 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__366 9 9 0#1)
  let w__367 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__367 8 8 0#1)
  let w__368 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__368 7 7 0#1)
  let w__369 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__369 6 6 0#1)
  let w__370 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__370 5 5 0#1)
  let w__371 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__371 4 4 0#1)
  let w__372 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__372 3 3 0#1)
  let w__373 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__373 2 2 0#1)
  let w__374 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__374 1 1 0#1)
  let w__375 ← (( do readReg HFGITR_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR_EL2 (Sail.BitVec.updateSubrange w__375 0 0 0#1)
  let w__376 ← (( do readReg ICC_SGI0R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_SGI0R_EL1 (Sail.BitVec.updateSubrange w__376 63 56 0b00000000#8)
  let w__377 ← (( do readReg ICC_SGI0R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_SGI0R_EL1 (Sail.BitVec.updateSubrange w__377 43 41 0b000#3)
  let w__378 ← (( do readReg ICC_SGI0R_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_SGI0R_EL1 (Sail.BitVec.updateSubrange w__378 31 28 0b0000#4)
  let w__379 ← (( do readReg FPCR ) : SailM (BitVec 64) )
  writeReg FPCR (Sail.BitVec.updateSubrange w__379 63 27 0b0000000000000000000000000000000000000#37)
  let w__380 ← (( do readReg FPCR ) : SailM (BitVec 64) )
  writeReg FPCR (BitVec.update w__380 14 (Bit 0#1))
  let w__381 ← (( do readReg FPCR ) : SailM (BitVec 64) )
  writeReg FPCR (Sail.BitVec.updateSubrange w__381 7 3 0b00000#5)
  let w__382 ← (( do readReg CNTHVS_CTL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHVS_CTL_EL2 (Sail.BitVec.updateSubrange w__382 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__383 ← (( do readReg ID_AA64PFR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64PFR1_EL1 (Sail.BitVec.updateSubrange w__383 23 20 0b0000#4)
  let w__384 ← (( do readReg ICC_DIR_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_DIR_EL1 (Sail.BitVec.updateSubrange w__384 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__385 ← (( do readReg SDER32_EL2 ) : SailM (BitVec 64) )
  writeReg SDER32_EL2 (Sail.BitVec.updateSubrange w__385 63 2
    0b00000000000000000000000000000000000000000000000000000000000000#62)
  let w__386 ← (( do readReg VSTCR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTCR_EL2 (Sail.BitVec.updateSubrange w__386 63 34 0b000000000000000000000000000000#30)
  let w__387 ← (( do readReg VSTCR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTCR_EL2 (BitVec.update w__387 32 (Bit 0#1))
  let w__388 ← (( do readReg VSTCR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTCR_EL2 (BitVec.update w__388 31 (Bit 1#1))
  let w__389 ← (( do readReg VSTCR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTCR_EL2 (Sail.BitVec.updateSubrange w__389 28 16 0b0000000000000#13)
  let w__390 ← (( do readReg VSTCR_EL2 ) : SailM (BitVec 64) )
  writeReg VSTCR_EL2 (Sail.BitVec.updateSubrange w__390 13 8 0b000000#6)
  let w__391 ← (( do readReg ID_AA64ISAR0_EL1 ) : SailM (BitVec 64) )
  writeReg ID_AA64ISAR0_EL1 (Sail.BitVec.updateSubrange w__391 3 0 0b0000#4)
  let w__392 ← (( do readReg PMMIR_EL1 ) : SailM (BitVec 64) )
  writeReg PMMIR_EL1 (Sail.BitVec.updateSubrange w__392 63 28
    0b000000000000000000000000000000000000#36)
  let w__393 ← (( do readReg ICV_IAR0_EL1 ) : SailM (BitVec 64) )
  writeReg ICV_IAR0_EL1 (Sail.BitVec.updateSubrange w__393 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__394 ← (( do (ICC_IGRPEN1_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_IGRPEN1_EL1_write
    (Mk_ICC_IGRPEN1_EL1_Type
      (set_slice 63 w__394 1 0b000000000000000000000000000000000000000000000000000000000000000#63)))
  let w__395 ← (( do (ICC_IGRPEN1_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_IGRPEN1_EL1_write (_update_ICC_IGRPEN1_EL1_Type_Enable w__395 0#1))
  let w__396 ← (( do readReg GPTBR_EL3 ) : SailM (BitVec 64) )
  writeReg GPTBR_EL3 (Sail.BitVec.updateSubrange w__396 63 40 0b000000000000000000000000#24)
  let w__397 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__397 63 31
    0b000000000000000000000000000000000#33)
  let w__398 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__398 28 19 0b0000000000#10)
  let w__399 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__399 18 15 0b0000#4)
  let w__400 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__400 14 13 0b00#2)
  let w__401 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (BitVec.update w__401 12 (Bit 0#1))
  let w__402 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__402 11 6 0b000000#6)
  let w__403 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__403 5 2 0b0000#4)
  let w__404 ← (( do readReg MDCCSR_EL0 ) : SailM (BitVec 64) )
  writeReg MDCCSR_EL0 (Sail.BitVec.updateSubrange w__404 1 0 0b00#2)
  let w__405 ← (( do readReg ID_MMFR5_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR5_EL1 (Sail.BitVec.updateSubrange w__405 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__406 ← (( do readReg ID_MMFR5_EL1 ) : SailM (BitVec 64) )
  writeReg ID_MMFR5_EL1 (Sail.BitVec.updateSubrange w__406 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__407 ← (( do readReg TTBR0_EL3 ) : SailM (BitVec 64) )
  writeReg TTBR0_EL3 (Sail.BitVec.updateSubrange w__407 63 56 0b00000000#8)
  let w__408 ← (( do readReg TTBR0_EL3 ) : SailM (BitVec 64) )
  writeReg TTBR0_EL3 (Sail.BitVec.updateSubrange w__408 4 3 0b00#2)
  let w__409 ← (( do readReg TTBR0_EL3 ) : SailM (BitVec 64) )
  writeReg TTBR0_EL3 (Sail.BitVec.updateSubrange w__409 63 48 0b0000000000000000#16)
  let w__410 ← (( do readReg PMCCFILTR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCCFILTR_EL0 (Sail.BitVec.updateSubrange w__410 63 32
    0b00000000000000000000000000000000#32)
  let w__411 ← (( do readReg PMCCFILTR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCCFILTR_EL0 (BitVec.update w__411 25 (Bit 0#1))
  let w__412 ← (( do readReg PMCCFILTR_EL0 ) : SailM (BitVec 64) )
  writeReg PMCCFILTR_EL0 (Sail.BitVec.updateSubrange w__412 19 0 0b00000000000000000000#20)
  let w__413 ← (( do readReg ICC_NMIAR1_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_NMIAR1_EL1 (Sail.BitVec.updateSubrange w__413 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__414 ← (( do readReg DBGCLAIMSET_EL1 ) : SailM (BitVec 64) )
  writeReg DBGCLAIMSET_EL1 (Sail.BitVec.updateSubrange w__414 63 32
    0b00000000000000000000000000000000#32)
  let w__415 ← (( do readReg DBGCLAIMSET_EL1 ) : SailM (BitVec 64) )
  writeReg DBGCLAIMSET_EL1 (Sail.BitVec.updateSubrange w__415 31 8 0b000000000000000000000000#24)
  let w__416 ← (( do (ICC_SRE_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_SRE_EL1_write
    (Mk_ICC_SRE_EL1_Type
      (set_slice 61 w__416 3 0b0000000000000000000000000000000000000000000000000000000000000#61)))
  let w__417 ← (( do (ICC_SRE_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_SRE_EL1_write (_update_ICC_SRE_EL1_Type_DIB w__417 0#1))
  let w__418 ← (( do (ICC_SRE_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_SRE_EL1_write (_update_ICC_SRE_EL1_Type_DFB w__418 0#1))
  let w__419 ← (( do (ICC_SRE_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_SRE_EL1_write (_update_ICC_SRE_EL1_Type_SRE w__419 0#1))
  let w__420 ← (( do readReg ICC_IAR0_EL1 ) : SailM (BitVec 64) )
  writeReg ICC_IAR0_EL1 (Sail.BitVec.updateSubrange w__420 63 24
    0b0000000000000000000000000000000000000000#40)
  let w__421 ← (( do readReg ESR_EL2 ) : SailM (BitVec 64) )
  writeReg ESR_EL2 (Sail.BitVec.updateSubrange w__421 63 56 0b00000000#8)
  let w__422 ← (( do readReg CONTEXTIDR_EL1 ) : SailM (BitVec 64) )
  writeReg CONTEXTIDR_EL1 (Sail.BitVec.updateSubrange w__422 63 32
    0b00000000000000000000000000000000#32)
  let w__423 ← (( do readReg ID_ISAR4_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR4_EL1 (Sail.BitVec.updateSubrange w__423 63 32
    0b00000000000000000000000000000000#32)
  let w__424 ← (( do readReg ID_ISAR4_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR4_EL1 (Sail.BitVec.updateSubrange w__424 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__425 ← (( do readReg ID_ISAR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR1_EL1 (Sail.BitVec.updateSubrange w__425 63 32
    0b00000000000000000000000000000000#32)
  let w__426 ← (( do readReg ID_ISAR1_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR1_EL1 (Sail.BitVec.updateSubrange w__426 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__427 ← (( do readReg PMUACR_EL1 ) : SailM (BitVec 64) )
  writeReg PMUACR_EL1 (Sail.BitVec.updateSubrange w__427 63 33 0b0000000000000000000000000000000#31)
  let w__428 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange w__428 63 34 0b000000000000000000000000000000#30)
  let w__429 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (BitVec.update w__429 32 (Bit 0#1))
  let w__430 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange w__430 63 35 0b00000000000000000000000000000#29)
  let w__431 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange w__431 27 26 0b00#2)
  let w__432 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (Sail.BitVec.updateSubrange w__432 19 14 0b000000#6)
  let w__433 ← (( do readReg DSPSR_EL0 ) : SailM (BitVec 64) )
  writeReg DSPSR_EL0 (BitVec.update w__433 5 (Bit 0#1))
  let w__434 ← (( do readReg RMR_EL2 ) : SailM (BitVec 64) )
  writeReg RMR_EL2 (Sail.BitVec.updateSubrange w__434 63 2
    0b00000000000000000000000000000000000000000000000000000000000000#62)
  let w__435 ← (( do readReg RMR_EL2 ) : SailM (BitVec 64) )
  writeReg RMR_EL2 (Sail.BitVec.updateSubrange w__435 1 1 0#1)
  let w__436 ← (( do readReg VNCR_EL2 ) : SailM (BitVec 64) )
  writeReg VNCR_EL2 (Sail.BitVec.updateSubrange w__436 11 0 0b000000000000#12)
  let w__437 ← (( do readReg PMINTENCLR_EL1 ) : SailM (BitVec 64) )
  writeReg PMINTENCLR_EL1 (Sail.BitVec.updateSubrange w__437 63 33
    0b0000000000000000000000000000000#31)
  let w__438 ← (( do readReg PMINTENCLR_EL1 ) : SailM (BitVec 64) )
  writeReg PMINTENCLR_EL1 (BitVec.update w__438 32 (Bit 0#1))
  let w__439 ← (( do readReg PMSELR_EL0 ) : SailM (BitVec 64) )
  writeReg PMSELR_EL0 (Sail.BitVec.updateSubrange w__439 63 5
    0b00000000000000000000000000000000000000000000000000000000000#59)
  let w__440 ← (( do (ICC_CTLR_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_CTLR_EL1_write
    (Mk_ICC_CTLR_EL1_Type (set_slice 44 w__440 20
      0b00000000000000000000000000000000000000000000#44)))
  let w__441 ← (( do (ICC_CTLR_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_CTLR_EL1_write (Mk_ICC_CTLR_EL1_Type (set_slice 2 w__441 16 0b00#2)))
  let w__442 ← (( do (ICC_CTLR_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_CTLR_EL1_write (Mk_ICC_CTLR_EL1_Type (set_slice 1 w__442 7 0#1)))
  let w__443 ← (( do (ICC_CTLR_EL1_read ()) ) : SailM (BitVec 64) )
  (ICC_CTLR_EL1_write (Mk_ICC_CTLR_EL1_Type (set_slice 4 w__443 2 0b0000#4)))
  let w__444 ← (( do readReg ID_ISAR6_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR6_EL1 (Sail.BitVec.updateSubrange w__444 63 32
    0b00000000000000000000000000000000#32)
  let w__445 ← (( do readReg ID_ISAR6_EL1 ) : SailM (BitVec 64) )
  writeReg ID_ISAR6_EL1 (Sail.BitVec.updateSubrange w__445 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__446 ← (( do readReg CNTP_CTL_EL0 ) : SailM (BitVec 64) )
  writeReg CNTP_CTL_EL0 (Sail.BitVec.updateSubrange w__446 63 3
    0b0000000000000000000000000000000000000000000000000000000000000#61)
  let w__447 ← (( do readReg HFGITR2_EL2 ) : SailM (BitVec 64) )
  writeReg HFGITR2_EL2 (Sail.BitVec.updateSubrange w__447 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__448 ← (( do readReg CNTHV_TVAL_EL2 ) : SailM (BitVec 64) )
  writeReg CNTHV_TVAL_EL2 (Sail.BitVec.updateSubrange w__448 63 32
    0b00000000000000000000000000000000#32)
  let w__449 ← (( do readReg SPSR_irq ) : SailM (BitVec 64) )
  writeReg SPSR_irq (Sail.BitVec.updateSubrange w__449 63 0
    0b0000000000000000000000000000000000000000000000000000000000000000#64)
  let w__450 ← (( do readReg SPSR_irq ) : SailM (BitVec 64) )
  writeReg SPSR_irq (Sail.BitVec.updateSubrange w__450 63 32 0b00000000000000000000000000000000#32)
  let w__451 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__451 63 8
    0b00000000000000000000000000000000000000000000000000000000#56)
  let w__452 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__452 7 7 0#1)
  let w__453 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__453 6 6 0#1)
  let w__454 ← (( do readReg ICH_MISR_EL2 ) : SailM (BitVec 64) )
  writeReg ICH_MISR_EL2 (Sail.BitVec.updateSubrange w__454 5 5 0#1)
  k

theorem seg1_part0 (cold : Bool) (k : SailM Bool) (hk : InScope k) :
    InScope (seg1_p0 cold k) := by
  unfold seg1_p0
  systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite.Seg1Parts
