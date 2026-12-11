/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.Arch.Translate.Internal.PropsUpd

/-!
# L1 Cycle Layer: Signed S3 Outcome Types (Combined Amendment 2026-12-09)

Exports `ExceptionOutcomeFrom`, `fetchEntryFp`, `SyncEnd`, `resetCheck`, `ReachFetch`,
`ReachExec`, `SyncEntry`, `CycleExc`, `CycleOutcome`, and `S3Conclusion` verbatim from the
signed combined S3 amendment (`66f0aaf9` / `b57f8476`), alongside `IsaWitness.Std.Cycle.ExceptionOutcome`
(re-exported from `Cycle.Defs`).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle
set_option autoImplicit false

/-- AMENDMENT (signed by Doug 2026-12-10): internal non-architectural / monitor registers written by a
program's calls on a path before a later call can take an exception (`.setExclusive` writes
`__ExclusiveMonitorSet` before `LDXR`/`LDXP` loads; `.pac` writes QARMA scratch `RC` before
`LDRAA`/`LDRAB` loads; `.timedWait` (WFET / WFIT) writes the wait state on normal return: decision 165, cleanup
3.4). Complete across all 35 `CallKind`s: every other call kind either writes no registers on normal return or is
terminal. -/
@[expose] def callKindWrites : CallKind → Footprint
  | .setExclusive => [.bBool .«__ExclusiveMonitorSet»]
  | .pac => [.field .RC]
  -- decision 112 / pipeline item 6: `.profile` is called mid-program (takenTail BRBE/SPE, Branch/Address,
  -- ConditionalCore, IsbBody) and writes the cycle-ambient profiling state (`profAmbient = CycleAmbient.tail`)
  | .profile => CycleAmbient.tail
  -- cleanup 3.4: the wait state (`S3TimedWaitCall.waitStateLocs`), all already in `takenLocs`
  | .timedWait => [.bBitVec_1 .EventRegister, .bBool .IsWFEsleep, .bBool .IsWFIsleep, .bBitVec_32 ._DormantCtlReg]
  | _ => []

/-- The union of `callKindWrites` over a form's declared calls (deduplicated). -/
def callWrites (cs : List CallKind) : Footprint :=
  (cs.flatMap callKindWrites).eraseDups

/-- DECISION (A) (boss 2026-12-11, strictly stronger receipt; for signature in l6-2's batch 2): the locations a census
program may leave changed when it takes an exception: every GPR and Z register, the census data locations, and the
branch bookkeeping (`_PC`, `Branchtypetaken`, `__BranchTaken`, `BTypeNext`: BTI, decision 159.2). Equal to `S3Exact.s3DataLocs ++ branchLocs`
(`S3CensusFp.censusLocs_eq_taken`). -/
@[expose] def takenLocs : Footprint :=
  ((List.finRange 31).map Loc.gpr ++ (List.finRange 32).map Loc.z ++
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
     -- EL0 MSR targets (decision 184, cleanup 3.3): SCXTNUM_EL0, DBGDTRTX_EL0
     .bBitVec_64 .SCXTNUM_EL0, .bBitVec_64 .DBGDTRTX_EL0,
     -- EL0 CNTP_* / CNTV_* under VHE redirection (E2H = TGE = 1) write the EL2 timers (decision 209)
     .bBitVec_64 .CNTHP_CTL_EL2, .bBitVec_64 .CNTHP_CVAL_EL2, .bBitVec_64 .CNTHV_CTL_EL2, .bBitVec_64 .CNTHV_CVAL_EL2,
     .bBitVec_64 .CNTHPS_CTL_EL2, .bBitVec_64 .CNTHPS_CVAL_EL2, .bBitVec_64 .CNTHVS_CTL_EL2, .bBitVec_64 .CNTHVS_CVAL_EL2]) ++
    [.field ._PC, .field .Branchtypetaken, .field .«__BranchTaken», .field .BTypeNext]

/-- A form's declared writes restricted to `takenLocs`: the pre-entry register writes of a taken exception. -/
@[expose] def takenWrites (ws : List Loc) : Footprint :=
  ws.filter (fun l => decide (l ∈ takenLocs))

end IsaWitness.Std.Cycle
end
