# S3 open-obligation inventory (ct-1) — call kinds without a register footprint

What S3 needs from every call reached by a census form: on every path, the call's register change is inside
the S3 measure for that path. The abort/taken path is measured by `PartTaken`'s
`ExceptionOutcomeTaken (d.witness.effects.writes ++ [.bInt .SEE])` from `sX`. The normal-end path is measured by the
S3ExecInv/S3ExecFrame write footprint (`s3DataLocs`, disjoint from `readyLocs`, `execFrameLocs`, `kmcLocs` and
translation control). `Prog.Writes`/`effects.writes` cover setRegs only (Schema `CallFrames` doc). No `CallFootprint`
exists for the kinds below. The other 28 kinds use `memCallWrites` (Memory/CallFootprints.lean, LS64Footprints.lean,
UserSysFootprint.lean).

Status (2026-12-10): rows 1-4 CLOSED (l6-2, main 242800f6, S3GcsUnreachable: unreachable under signed syncCfg noGcs). Rows 9-12 CLOSED (ct-1, S3DebugTxUnreachable: unreachable from signed fields). Row 14 in progress (l6-2: wait-state registers into censusDataLocs). Rows 5-8, 13 open.

| # | kind | S3 part | forms affected (785 census) | needed fact | proposed owner |
|---|------|---------|------------------------------|-------------|----------------|
| 1 | gcsPush | PartTaken | Branch BL, BLR, BLRA (GCS path) | GCS fault path regs ⊆ effects.writes ++ [SEE] | L1 footprints (Memory/CallFootprints) + ct-1 consumption |
| 2 | gcsPush | normal-end write frame | same | GCSPR_EL0 (+ any other) ⊆ s3DataLocs; GCSPR_EL0 already in censusDataLocs | L1 footprints |
| 3 | gcsPop | PartTaken | Branch RET, RETA (GCS path) | GCS check fault regs ⊆ effects.writes ++ [SEE] | L1 footprints + ct-1 |
| 4 | gcsPop | normal-end write frame | same | GCSPR_EL0 ⊆ s3DataLocs | L1 footprints |
| 5 | sys | PartTaken | Sys, Sysl, Mrs, Msr, MsrImmediate (fullWitness) | trap/access-check entry regs ⊆ effects.writes ++ [SEE] | L1 footprints (opaqueSys class) |
| 6 | sys | normal-end write frame | same | at EL0 the reachable SysOps' register writes ⊆ s3DataLocs (or the forms are shown to reach .sys only on trap paths) | L1 footprints / System forms owner |
| 7 | sysInstr128 | PartTaken | Sysp | as row 5 | L1 footprints |
| 8 | sysInstr128 | normal-end write frame | Sysp | as row 6 | L1 footprints |
| 9 | debug | PartTaken | Dcps1-3, Hlt | DCPS/Halt entry regs ⊆ effects.writes ++ [SEE], or show unreachable at EL0 outside Debug state (UNDEFINED first) | System forms owner |
| 10 | debug | PartFormEnd / normal-end frame | Dcps1-3, Hlt | normal end keeps EL0 and writes ⊆ s3DataLocs, or unreachable | System forms owner |
| 11 | failDsbTransaction | PartTaken | Dsb (DsbForms) | FailTransaction regs (TSTATE, GPRs, PC) ⊆ measure, or TME-off unreachability | System forms owner |
| 12 | failDsbTransaction | normal-end write frame | Dsb | as row 11 | System forms owner |
| 13 | timedWait | PartTaken | Wfet, Wfit | WFxT trap entry regs ⊆ effects.writes ++ [SEE] | L1 footprints (userSys class) |
| 14 | timedWait | normal-end write frame | Wfet, Wfit | event-register / wait-state writes ⊆ s3DataLocs | L1 footprints |
| 15 | atomicRCW, tagRead, tagWrite | — | none in census | no S3 obligation; footprint still missing at L1 | L1 footprints (low priority) |

Rows 1–14 are each open until the fact is proved, or the form is excluded from the census with a recorded reason.
Form membership comes from `calls := [...]` literals in Forms plus inv-wit.txt. Per-form path reachability is not
yet checked, so a row may shrink when a call is shown to be reachable only on a path S3 already handles.

## Closures

- Rows 1-4 (gcsPush/gcsPop): S3GcsUnreachable (l6-2, main 242800f6). FEAT_GCS is off under ExecFrame (signed syncCfg).
- Rows 9-12 (debug in DCPS1-3/HLT, failDsbTransaction in DSB): S3DebugTxUnreachable (ct-1). Zero new hypotheses:
  - DCPS: haltedAt = false from StepReady.off.noHalt.edscr (EDSCR.STATUS in {1,2}): dcps_body_run_of_stepReady.
  - HLT: EDSCR.HDE = 0 from the same field, so allowed = false and the skip list is empty: hlt_prog_run_of_stepReady.
  - DSB: inTransaction = false from signed UserReadyCycle.noTx at the fetch state, carried to sX through fetchRegs and userMid (userMid_keeps_tx, noTx_of_reachExec): dsb_prog_run_of_noTx.
  - Non-vacuity s3_debugTx_sat (ADD pilot reached state); negative controls dcps_body_run_of_halted, hlt_prog_test_of_allowed, dsb_prog_run_of_inTransaction.
  - Landed on main 1a7a9f1a (via modsys; NoTx became a non-exposed def with noTx_iff).
- Rows 13-14: closed by l6-2 on main (43d82fd4).
- EL3 trap residue of exception calls: S3El3Traps (EL3VecTrap, EL3As0Trap, EL3TrapCall; main 59bc4aca), carried as the named el3Traps hypothesis of s3_partTaken_of_gaps; Doug signed EL3 as an allowed synchronous target (2026-12-10).
