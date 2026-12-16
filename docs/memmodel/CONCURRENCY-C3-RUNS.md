# Lane CO: runs with barrier events, one C2 premise, vDSO snapshot consumer

Companion to `CONCURRENCY-C1-C3.md` (landed; its owner is now launch-1, so this note is a new file).
It supersedes open items 1 and 2 of that note. All modules are new (additive). Imports are wired
through the new export modules `Std/MemModel/Export/ConcurrencyRuns` and
`Std/MemModel/Bridge/Export/ConcurrencyRuns`. burn-5 PASS r5 (msg 20261216T213956.350475Z-f459).

| Stage | Theorem | Module | Hypotheses |
|---|---|---|---|
| C3.4 run | `MemModelSeqlockRun.seqlock_run_pass_sail` (internal: `Seqlock.seqlock_run_pass`) | Release/Export/MemModelSeqlockRun | `RealizesRunMTBar` and `BlocksAtAtomicMTB` with `bars := runBars R` (burn-5 r4 B1); reads `ExtToWrites`. The reader ordering is DERIVED from the logs' `DMB LD`; `WO` = atomic step order |
| C3 consumer | `MemModelSeqlockRun.vdso_seqlock_snapshot` | Release/Export/MemModelSeqlockRun | as C3.4 run + `WriterProtocol` (named kernel obligation: data written only by kernel atomic steps; seq bumped before data). The data read returns the `co`-latest kernel data store before the accepted counter write |
| C2 premise | `ConformsRunMTBarSail`, `conformsRunMTA_of_bar` | Release/Export/MemModelSeqlockRun | the barrier form implies `ConformsRunMTA` (`Conformance.restrict`, generic `CatEmbed.consistent_pull`): ONE C2 premise |
| bridge | `runBars`, `barsOnCycles_runBars` | Std/MemModel/Bridge/RunBars | none. Barrier kinds come from the Sail cycle logs; Nonshareable/speculation barriers are dropped (conservative) |
| rule 13 | `MemModelSeqlockRunWitness.pass`, `reader_sees_data`, `proto`, `snapshot` | Release/Export/MemModelSeqlockRunWitness | none. Kernel writes seq=1, data, seq=2 as 3 atomic steps; reader runs `LDR; DMB ISHLD; LDR; DMB ISHLD; LDR` |

## Open items (burn-5 r5 numbering)

- O1 StxrFail: see `CONCURRENCY-C1-C3.md` item 1.
- O2 (run barrier events): CLOSED by this note.
- O3 hand-built witness logs: the N-thread Sail-side hypotheses are not exercised.
- O4 consumer rules: N1 granularity, caller continuity.
- O5 `WriterProtocol`: discharge it for every EVEN counter write. Parity comes from the reader's
  check; clause (1) comes from vvar being read-only at EL0.
- O6 single-cycle multi-access reads: an `LDP` pair inside one cycle is not ordered by the derived
  reader ordering.
- `SeqlockPassEquiv` (full post-pass state equivalence) is NOT claimed.
- The C4 design draft is in `C4-DESIGN-DRAFT.md` (docs only).
