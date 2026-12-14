/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchRegs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

@[expose] public section
noncomputable section

/-! [F] (D903): Step-layer prefix/fetch/mid chain facts for `s3_partMid`, `reachExec_execInv`,
`memPremises_reachExec`, and `s3_partReadyExec`. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.S3ExecChain
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg

/-- Bookkeeping locations written by `userMid` (excluding `_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`,
which `PMUEvent` and `SPEPreExecution` preserve). -/
def userMidFp : Footprint :=
  [.field .PMUEventAccumulator, .bBool .__last_branch_valid, .field .SPESampleOpType,
   .bBitVec_2 .SPESampleClass, .bBitVec_8 .SPESampleSubclass, .bBool .SPESampleSubclassValid,
   .bBitVec_64 .SPESampleEvents, .bVector_BitVec_64_32 .SPESampleAddress,
   .bVector_Bool_32 .SPESampleAddressValid, .bBool .SPESamplePreviousBranchAddressValid,
   .bBitVec_64 .PMICNTR_EL0, .bBitVec_64 .PMOVSSET_EL0, .bBitVec_64 .PMOVSCLR_EL0,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .PMCCNTR_EL0,
   .field .__BranchTaken, .bBool .__ExclusiveMonitorSet, .field .__ThisInstrEnc,
   .bBitVec_32 .__ThisInstr, .bBitVec_4 .__currentCond]

class Facts : Prop where
  reachFetch_step :
    ∀ {s s4 : State} {drawn : __InstrEnc × BitVec 32},
      CycleExecReady s → ReachFetch s s4 drawn →
      CycleExecReady s4 ∧ s4.mem = s.mem ∧ s4.tags = s.tags ∧
      s4.regs = { Register._EDSCR.set
          (_update_EDSCR_Type_PipeAdv (IsaWitness.Std.Exception.edscrB s.regs) 1#1) s.regs with
        ShouldAdvanceIT := false, ShouldAdvanceSS := true }
  ifetchAcc_scoped_step :
    ∀ {s : State}, CycleExecReady s →
      ∃ a, ifetchAcc s = some a ∧
        a.acctype = .AccessType_IFETCH ∧ a.el = 0#2 ∧
        a.ss = .SS_NonSecure ∧ Translate.accessOf a true = fetchAccess ∧
        a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
        a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false
  fetch_mapped_regs_step :
    ∀ {s4 sF : State} {w : BitVec 32},
      CycleExecReady s4 → FetchScope s4 → fetchWord? s4 s4.regs._PC = some w →
      (__FetchInstr s4.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF →
      sF.regs = fetchRegs s4 s4.regs._PC ∧ CycleExecReady sF
  userMid_step :
    ∀ (sF : State) (enc : __InstrEnc) (opcode : BitVec 32),
      CycleExecReady sF →
      ∃ sX, userMid enc opcode sF = .ok () sX ∧
        CycleExecReady sX ∧
        sX.mem = sF.mem ∧ sX.tags = sF.tags ∧
        Register.__ThisInstrEnc.get sX.regs = enc ∧
        Register.ShouldAdvanceIT.get sX.regs = Register.ShouldAdvanceIT.get sF.regs ∧
        Footprint.restore userMidFp sF.regs sX.regs = sF.regs

end IsaWitness.ModelIface.Step.S3ExecChain
