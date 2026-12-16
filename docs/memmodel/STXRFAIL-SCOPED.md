# Lane CO: O-StxrFail, scoped form (Doug go 20261216T214519)

New file (the landed `CONCURRENCY-C1-C3.md` is owned by launch-1). It updates open item 1 of that
note and item O1 of `CONCURRENCY-C3-RUNS.md`.

**Proved:** `Release/Export/MemModelStxrFailScoped.stxrFailPathNoExplicitWriteCT :
StxrFailPathNoExplicitWriteCT` (axioms std3).
- The definition has the same 13 components as `Bridge.StxrFailPathNoExplicitWrite`, except the
  monitor check.
- The monitor check (`AArch64_ExclusiveMonitorsPass`) is covered for `.ok` runs from CT-scope states:
  EL20 regime, no RME, debug off (MDE = HDE = 0), AArch64 EL0, backed data memory, `.ok`
  translation, model TLB off, width 1..16, footprint invariant `ExecInvW`/`WriteFpOK`.
- The model facts classes (`StepFacts`, ...) are instance arguments, as in the CT theorems.

| Piece | Module | What |
|---|---|---|
| walk closure | ModelIface/Step/Leak/Internal/StxrFail/WalkEventX | instance of the CT lane's generic closure (`WalkEventPred`, `translateAddress_walkEventP`, main e8797c45d) with `WalkEventX` = `WalkEventV3` and not an SME/DCZero/GCS write; gives `translateAddress_walkEventX`. The earlier `L6WalkX` copy is deleted (D821, boss option b) |
| address check | ModelIface/Step/Export/StxrFailWalkX | `walkEventsXOfRegs`, `monitorAddress_walkX` |
| monitor check | Release/Export/MemModelStxrFailScoped | `explicitWrite_cases`, `exclusivePass_noArchExtra`, `exclusivePass_noExplicitWrite` (with the CT lane's `exclusivePass_noSve_ready`) |
| rest of the path | ModelIface/Step/Leak/Internal/StxrFail/Frames | event frames (`Preserves eventsObs`, every result) for X_read, X_set, SP_read, CheckSPAlignment, CreateAccDescExLDST, BigEndian, SPESetDataVirtualAddress, assert |

**Instruction level (burn-5 r7 R7-1, r8 R8-1), proved:**
`MemModelStxrFailScoped.stxr_fail_noExplicitWrite` and `stxr_explicitWrite_monitorPassed` (std3).
- Factorization: the STORE form of `execute_aarch64_instrs_memory_exclusive_single` equals
  `stxrPre >>= monitor check >>= stxrTail`. `stxrPre` and `stxrTail` are verbatim copies of the
  model source, and the equality is proved by `rfl` (`StxrFail.stxr_store_factor`).
- Statement: a successful run from a CT-scope state `st` IS its own prelude run (`stxrPre st = .ok p
  u`), then the monitor check on `p.1` from `u` (`= .ok b v`), then `stxrTail ... b v = .ok () fin`.
  These are deterministic, so `b` is THIS run's outcome (R8-1). If `b = false`, there is no bridge
  explicit write in `eventDelta st fin`.
- Contrapositive `stxr_explicitWrite_monitorPassed`: a logged explicit write implies this run's
  monitor check returned `true`. This is the form `runLxsxMT`'s soundness needs.
- Proof: the prelude keeps registers, memory, tags and events (success frames on `rmteObs`), so
  the CT scope carries to `u` (`sI_same`). After a failed check, the tail keeps the event log.
- This is the consumer form. A failed-STXR cycle log in scope has no explicit write, so the
  condition on `lxsx_run_atomic` is now "conditional on the CT scope", not "conditional on O1".
- Finding: the per-function lists are INCOMPLETE. The failure path also runs
  `SPESampleExtendedLoadStore` (when an SPE sample is in flight, after `X_set`). It is missing from
  my scoped `StxrFailPathNoExplicitWriteCT` and from the landed unconditional
  `Bridge.StxrFailPathNoExplicitWrite`. Its event frame is proved (`StxrFail.Frames`). The
  instruction-level theorem covers it, because it is derived from the code, not from the list.
  Erratum: the landed definition's component list should also include `SPESampleExtendedLoadStore`.

**Still OPEN:** the unconditional `StxrFailPathNoExplicitWrite` (route (b): a generator run over the
cone), and monitor-check runs ending in `.error`. An abort inside the check is an exception exit,
not a failed STXR.

**Monitor model (burn-5 r6, reviewer-3):**
- `IsExclusiveLocal`/`IsExclusiveGlobal` are `undefined_bool_at` oracles, and
  `ClearExclusiveByAddress` is a `Unit` stub. So Sail admits a failed STXR with the monitor set,
  and also a successful STXR after another thread's write: it is permissive both ways.
- LL/SC atomicity therefore comes ONLY from the C2 premise (the cat `atomic` axiom in
  `ConformsRunMTX`/`ConformsRunMTBarSail`), never from Sail. No lane statement assumes that a store
  clears a monitor.
- Erratum for the landed `MemModelLLSCWitness` module doc: step 1's description "(clears thread 0's
  monitor)" is narrative only. The STXR's failure at step 2 is given by its log, and no proof uses
  monitor clearing.

**Descriptor writes of a failed STXR (burn-5 r6):**
- The monitor check's translation may log `AK_ttw` AF/DBM descriptor writes (Arm: IMPLEMENTATION
  DEFINED). These are not cat events (`armCls` gives `none`).
- Like every logged write, they are replayed by `MemReify.applyEvent`/`replayWrites`.
  `memFlagsOnlyAt_applyEvent` preserves the side-flags relation across them, so
  `SideFlagsOnly`/`SideAt` accounts for them. Nothing in that path is STXR-specific.
