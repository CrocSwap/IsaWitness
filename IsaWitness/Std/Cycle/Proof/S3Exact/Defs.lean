/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.UserView.Agreement.Internal.ConcreteBranchAgreement
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.Proof.S3Narrow
import all IsaWitness.Std.Cycle.Proof.S3Narrow
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady

/-!
# S3 (c): exact register writes (prototype on ADD/SUB immediate)

The generated bundles certify `writes := userLocs ++ extras`, which includes `PSTATE.EL`, `_PC`, ELR/SPSR. For the
readiness frame of S3 (c) we need the exact footprint union, re-proved here with the bundles' own tactic.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open ArmFull.Register (SPESampleInFlight EDECR MDSCR_EL1)

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- All general-purpose registers. -/
def gprLocs : List Loc := (List.finRange 31).map Loc.gpr

/-- Locations an ordinary data-processing body may write without disturbing execution readiness. -/
def DataLoc (l : Loc) : Prop := l = .bInt .SEE ∨ (∃ d, l = .gpr d) ∨ l = .field .SP_EL0

/-- The registers `CycleExecReady` reads outside `S3Narrow.branchReads`, as equalities between two register files. -/
private structure ReadyRegsEq (r r' : Regs) : Prop where
  edscr : Register._EDSCR.get r' = Register._EDSCR.get r
  mdccsr : Register.MDCCSR_EL0.get r' = Register.MDCCSR_EL0.get r
  oseccr : Register.OSECCR_EL1.get r' = Register.OSECCR_EL1.get r
  edecr : (EDECR).get r' = (EDECR).get r
  mdscr : (MDSCR_EL1).get r' = (MDSCR_EL1).get r
  spe : (SPESampleInFlight).get r' = (SPESampleInFlight).get r
  el : r'.PSTATE.EL = r.PSTATE.EL
  nrw : r'.PSTATE.nRW = r.PSTATE.nRW
  feat : r'.FeatureImpl = r.FeatureImpl
  scr : Register.SCR_EL3.get r' = Register.SCR_EL3.get r
  pmu : Register.NUM_PMU_COUNTERS.get r' = Register.NUM_PMU_COUNTERS.get r
  emu : r'.__emulator_termination_opcode = r.__emulator_termination_opcode
  edesr : Register.EDESR.get r' = Register.EDESR.get r

/-- The locations of the `ReadyRegsEq` registers. -/
def readyEqLocs : List Loc :=
  [.bBitVec_32 ._EDSCR, .bBitVec_64 .MDCCSR_EL0, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
   .bBitVec_64 .MDSCR_EL1, .bBool .SPESampleInFlight, .pstate .EL, .pstate .nRW, .field .FeatureImpl,
   .bBitVec_64 .SCR_EL3, .bInt .NUM_PMU_COUNTERS, .field .«__emulator_termination_opcode», .bBitVec_32 .EDESR]

/-- The locations of the `ReadyRegsEq` registers, plus `Branchtypetaken`. -/
def readyRegLocs : List Loc := readyEqLocs ++ [.field .Branchtypetaken]

/-- Everything execution readiness reads. -/
def readyLocs : List Loc := S3Narrow.branchReads ++ readyRegLocs

/-- The per-update readiness condition for `prog_runOK_sat`: no overlap with readiness reads other than
`Branchtypetaken`, which, if written, is written off RESET. -/
def ReadySet (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  (∀ k ∈ S3Narrow.branchReads ++ readyEqLocs, ∀ l' ∈ fp, LocAlg.overlap k l' = false) ∧
    ∀ s r, BttNotReset r → BttNotReset (g s r)

/-- The non-GPR/Z data locations of (c): every location any of the 661 walked witnesses writes, outside the
branch registers (walker census, ct-1 scratch walk1.tsv), plus the EL0-writable system state written by the system
forms (rows 5-8), the exclusive-monitor and wait state (ct-1), and the registers written by EL0 `MSR SCXTNUM_EL0` /
`MSR DBGDTRTX_EL0` (decision 184). -/
def censusDataLocs : List Loc :=
  [.bInt .SEE, .bBitVec_8 .SPESampleSubclass, .bBitVec_2 .SPESampleClass, .bBool .SPESampleSubclassValid,
   .field .SP_EL0, .field .FPSR, .nzcv, .bBitVec_64 .SPESampleEvents, .field .SPESampleOpType,
   .bBitVec_64 .GCSPR_EL0, .field .BTypeCompatible,
   -- EL0-writable system state (sys forms, rows 5-8): PSTATE masks and controls (entry reads, so T-mode only)
   .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .DIT, .pstate .SSBS, .pstate .TCO,
   .field .FPCR, .bBitVec_64 .TPIDR_EL0, .bBitVec_64 .TPIDR2_EL0,
   .bBitVec_64 .PMCR_EL0, .bBitVec_64 .PMSELR_EL0, .bBitVec_64 .PMCCNTR_EL0, .bBitVec_64 .PMCNTENSET_EL0,
   .bBitVec_64 .PMOVSCLR_EL0, .bBitVec_64 .PMCCFILTR_EL0, .bBitVec_64 .PMSWINC_EL0, .bBitVec_64 .PMXEVCNTR_EL0,
   .bVector_BitVec_64_32 .PMEVCNTR_EL0, .bBitVec_64 .CNTV_CTL_EL0, .bBitVec_64 .CNTV_CVAL_EL0,
   .bBitVec_64 .CNTP_CTL_EL0, .bBitVec_64 .CNTP_CVAL_EL0, .bInt .__clock_divider, .bInt .__last_cycle_count,
   -- exclusive monitor and wait state (ct-1)
   .bBool .__ExclusiveMonitorSet, .bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep,
   .bBitVec_32 ._DormantCtlReg, .field .RC,
   -- EL0 MSR targets (decision 184, cleanup 3.3)
   .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
   -- EL0 CNTP_* / CNTV_* under VHE redirection write the EL2 timers (decision 209)
   .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2, .bBitVec_64 .CNTHV_CVAL_EL2,
   .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2, .bBitVec_64 .CNTHVS_CVAL_EL2]

/-- The uniform data write list for (c): every GPR and Z register, plus the census data locations. -/
def s3DataLocs : List Loc :=
  (List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++ censusDataLocs

end

end IsaWitness.Std.Cycle.Proof
