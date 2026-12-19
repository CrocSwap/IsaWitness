/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.CycleExecuteFrames
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def instructionTemps : List Loc :=
  [.field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
   .bBitVec_32 .__ThisInstr, .bBitVec_4 .__currentCond,
   .bBool .__InstructionStep, .field .BTypeCompatible, .bBool .InGuardedPage]

/-- The writable bookkeeping fields that do not affect the readiness queries. -/
def bookkeepingReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with
    PMUEventAccumulator := replacement.PMUEventAccumulator
    SPESampleOpType := replacement.SPESampleOpType
    __BranchTaken := replacement.__BranchTaken
    __ThisInstrEnc := replacement.__ThisInstrEnc
    BTypeCompatible := replacement.BTypeCompatible
    bank_Bool := original.bank_Bool
      |>.set .__last_branch_valid (replacement.bank_Bool .__last_branch_valid)
      |>.set .SPESampleSubclassValid (replacement.bank_Bool .SPESampleSubclassValid)
      |>.set .SPESamplePreviousBranchAddressValid (replacement.bank_Bool
        .SPESamplePreviousBranchAddressValid)
      |>.set .__ExclusiveMonitorSet (replacement.bank_Bool .__ExclusiveMonitorSet)
      |>.set .__InstructionStep (replacement.bank_Bool .__InstructionStep)
      |>.set .InGuardedPage (replacement.bank_Bool .InGuardedPage)
    bank_BitVec_2 := original.bank_BitVec_2
      |>.set .SPESampleClass (replacement.bank_BitVec_2 .SPESampleClass)
    bank_BitVec_4 := original.bank_BitVec_4
      |>.set .__currentCond (replacement.bank_BitVec_4 .__currentCond)
    bank_BitVec_8 := original.bank_BitVec_8
      |>.set .SPESampleSubclass (replacement.bank_BitVec_8 .SPESampleSubclass)
    bank_BitVec_32 := original.bank_BitVec_32
      |>.set .__ThisInstr (replacement.bank_BitVec_32 .__ThisInstr)
    bank_BitVec_64 := original.bank_BitVec_64
      |>.set .SPESampleEvents (replacement.bank_BitVec_64 .SPESampleEvents)
      |>.set .PMICNTR_EL0 (replacement.bank_BitVec_64 .PMICNTR_EL0)
      |>.set .PMOVSSET_EL0 (replacement.bank_BitVec_64 .PMOVSSET_EL0)
      |>.set .PMOVSCLR_EL0 (replacement.bank_BitVec_64 .PMOVSCLR_EL0)
      |>.set .PMCCNTR_EL0 (replacement.bank_BitVec_64 .PMCCNTR_EL0)
    bank_Vector_BitVec_64_32 := original.bank_Vector_BitVec_64_32
      |>.set .SPESampleAddress (replacement.bank_Vector_BitVec_64_32 .SPESampleAddress)
      |>.set .PMEVCNTR_EL0 (replacement.bank_Vector_BitVec_64_32 .PMEVCNTR_EL0)
    bank_Vector_Bool_32 := original.bank_Vector_Bool_32
      |>.set .SPESampleAddressValid (replacement.bank_Vector_Bool_32 .SPESampleAddressValid) }

def readinessDebug (s : State) : BitVec 32 × BitVec 64 × BitVec 64 :=
  (Register._EDSCR.get s.regs, Register.BRBFCR_EL1.get s.regs, Register.BRBTS_EL1.get s.regs)

/-- The implementation and security control observations used by the downstream epilogue. -/
def cycleConfig (r : Regs) := (r.FeatureImpl, Register.SCR_EL3.get r)

end IsaWitness.Std.UserView.CycleExecuteFrames
