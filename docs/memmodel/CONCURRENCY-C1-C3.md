# Lane CO (D1976): concurrency in the IsaWitness memory model, stages C1-C3

Branch `conc/c1` (worktree gb10 `~/fleet/rw/isaw-conc`). All modules are new (add-only), chip-agnostic
(D1629: the variant is a parameter), std3 axioms only, no sorry / native_decide / opaque / premise axiom.

## What is proved

| Stage | Theorem | Module | Hypotheses (named) |
|---|---|---|---|
| C1.1 | `crossAgentForward_of_blocks` | Bridge/LinearizeMT | `RealizesRunMT`, `BlocksAtBoundariesMT` |
| C1.2 | `obs_chain_cycle_MT`, `run_userCycleSCRun_at_memAt_MT` | Bridge/ObsChainMT | `RealizesRunMT`, `Cat.Consistent`, `CrossAgentForward`, coverage/range, (`Side`) |
| C1.3 | `seqAArch64_memory_of_run_MT` (SC-interleaving premise, NOT weak memory) | Release/Export/MemModelRunMT | `ConformsRunMTB` + B6's `hlog`/`hobs`/`hside`/`hcov`/`hrange`/`OSAtomicObligation` |
| C1 | `seqRunMemB_of_crossAgentForward` (generic) | Release/Export/MemModelRunMT | any consistent realisation with `CrossAgentForward` |
| C2.1 | `Atomic.rmw_no_intervening` | Std/MemModel/Atomic | `MultiPEExec`, `WellFormed`, `Cat.Consistent`, `NoPoInterveningWrite` |
| C2.2 | `Atomic.rmw_reads_co_pred` | Std/MemModel/Atomic | same |
| C2.3 | `lxsx_run_atomic` | Release/Export/MemModelConcurrency | `RealizesRunMTX`, `Cat.Consistent`, `NoPoInterveningWrite` |
| C3.1 | `runMT_multiPE`, `runMTX_multiPE` | Release/Export/MemModelConcurrency | realisation only |
| C3.2 | `drf_sc_run`, `local_drf_run` | Release/Export/MemModelConcurrency | `Cat.Consistent`, `DataRaceFree(At)` |
| C3.3 | `crossAgentForward_of_drf` | Release/Export/MemModelConcurrency | `DataRaceFree`, `StepForward R (hb ex)` |
| C1/C3 | `crossAgentForward_of_atomic_drf`, `seqAArch64_memory_of_run_weak` (the weak-memory claim) | Release/Export/MemModelConcurrency | `ConformsRunMTA` (atomic steps boundary-ordered, user threads not) + user-event DRF + hb-compatible step order |
| C3 | `seqAArch64_memory_of_run_DRF` (global DRF; vacuous when OS writes race) | Release/Export/MemModelConcurrency | `ConformsRunMT` + global DRF + hb-compatible step order |
| rule 13 | `MemModelConcurrencyWitness.witness`, `not_drf` | Release/Export/MemModelConcurrencyWitness | none: 2-thread lock handoff + MP + OS write, all hypotheses discharged |
| rule 13 | `MemModelLLSCWitness.llsc_atomic`, `failed_attempt_unpaired` | Release/Export/MemModelLLSCWitness | none: LDXR/STXR with a failed attempt |
| C3.4 | `Seqlock.seqlock_read_snapshot` | Std/MemModel/SeqlockReader | `WellFormed`, `ReadPass`, writer order `WO` acyclic with `ob` |
| C3.4 run | `MemModelSeqlockRun.seqlock_run_pass_sail` (internal: `Seqlock.seqlock_run_pass`) | Release/Export/MemModelSeqlockRun | `RealizesRunMTBar`, `BlocksAtAtomicMTB` with `bars := runBars R` (burn-5 r4 B1), reads `ExtToWrites`; reader ordering DERIVED from the logs' `DMB LD`; `WO` = atomic step order |
| C3 consumer | `MemModelSeqlockRun.vdso_seqlock_snapshot` | Release/Export/MemModelSeqlockRun | as C3.4 run + `WriterProtocol` (named kernel obligation: data written only by kernel atomic steps; seq bumped before data); the data read returns the `co`-latest kernel data store before the accepted counter write |
| C2 premise | `ConformsRunMTBarSail`, `conformsRunMTA_of_bar` | Release/Export/MemModelSeqlockRun | the barrier form implies `ConformsRunMTA` (`Conformance.restrict`, generic `CatEmbed.consistent_pull`): ONE C2 premise |
| bridge | `runBars`, `barsOnCycles_runBars` | Std/MemModel/Bridge/RunBars | none (barrier kinds from Sail cycle logs; Nonshareable/speculation barriers dropped, conservative) |
| rule 13 | `MemModelSeqlockRunWitness.pass`, `reader_sees_data` | Release/Export/MemModelSeqlockRunWitness | none: kernel seq=1,data,seq=2 as 3 atomic steps; reader `LDR; DMB ISHLD; LDR; DMB ISHLD; LDR` |

## Design

- An N-thread run is Option B's `HwRunTrace` plus `thr : Nat → Nat` (the user thread of each cycle
  step), so the event carrier `RunEv R` and every B1-B5 carrier lemma are reused. Agent ids: user thread
  `t` ↦ `2t`, atomic step `i` ↦ `2i+1`; `runPoMT` orders cycles only within a thread.
- The obs chain is proved once, over `CrossAgentForward` (cross-agent `rf`/`co`/`fr` go forward in step
  order). C1 gets it from `BlocksAtBoundariesMT`; C3 from DRF and an hb-compatible step order.
- Proof device: the single-thread shadow `stShadow R ex` (Option B metadata and `po`, same `rf`/`co`) is a
  `RealizesRunV2` execution, so B3's `linSrc` applies; the three B4 ordering theorems are re-proved for it
  from the N-thread execution's own `Cat.Consistent` (no consistency of the shadow is needed).
- LL/SC: `LDXR`/`STXR` are two cycles; the per-cycle bridge pairs exclusives only inside one log.
  `runLxsxMT` adds cross-cycle pairs (same thread, same byte, no third-cycle exclusive between);
  `RealizesRunMTX` adds them to `rmw`/`lxsx`, as herd7 does.

## Open items (not hidden)

burn-5 r5 numbering: O1 StxrFail, O3 hand-built witness logs (N-thread Sail-side hypotheses not
exercised), O4 consumer rules (N1 granularity, caller continuity), O5 `WriterProtocol` (discharge
for every EVEN counter write; parity from the reader's check; clause (1) from vvar read-only at
EL0), O6 single-cycle multi-access reads (an `LDP` pair inside one cycle is not ordered by the
derived reader ordering). `SeqlockPassEquiv` is not claimed. O2 (run barrier events) is CLOSED.

1. **O-StxrFail** (named OPEN, `Bridge/StxrFail`): a failed store-exclusive logs no explicit write,
   stated per function on the failure path (`NoExplicitWrite`). The status register does NOT identify
   failure (`ExclusiveMonitorsStatus ()` is undefined on success), so it cannot be stated on status.
   Measured (2026-12-16): of the 614 functions in the `AArch64_ExclusiveMonitorsPass` cone, only 9 can
   reach a memory write (S1/S2 walk to `AArch64_MemSwapTableDesc` to `PhysMemWrite`, the hardware
   AF/DBM descriptor update). Two discharge routes:
   (a) Scoped. The CT lane's `L6MonitorNoSve.exclusivePass_noSve` gives `dataVATraceV3 = []` for every
   `.ok` run under the CT release scope. A further lemma must exclude SME/DCZero/GCS arch writes, which
   `armCls` counts and `isExplicitV3` does not.
   (b) Unconditional. A guarded `ClosedOnMem` copy (memWrite only for non-explicit requests), a generator
   run over the cone, and manual lemmas for the 9 walk functions. Awaiting boss's choice.
2. **Barrier events on runs** (partly closed). `Interface/RunMTBar` adds one event per barrier of a cycle
   (`RunEvB`, `runPoMTB`), `Bridge/RunBars` reads the kinds from the Sail logs, and `SeqlockRun` derives
   `ReadPass`'s ordering from `DMB LD` cycles on runs. `ConformsRunMTBarSail` implies `ConformsRunMTA`
   (`conformsRunMTA_of_bar`). The vDSO reader consumer `vdso_seqlock_snapshot` is
   proved. It is conditional on `WriterProtocol` (kernel side, C4), on the barrier/cycle placement of
   the pinned loop (`VdsoAnchor` offsets, taken as run hypotheses) and on `ExtToWrites` for the
   reads. Deriving `SeqlockPassEquiv` (full post-pass state) from it is not attempted. That consumer needs the pass equivalence (`SeqlockPassEquiv`) to follow from `seqlock_run_pass`
   plus parity (the counter is even and unchanged), with `inSec` pinned to the vDSO anchor.
3. **hb-compatible step order.** C3's consumer takes `StepForward R (hb ex)` for every consistent
   realisation. Existence of a thread-order-preserving reordering of a run with this property (topological
   sort of the step-level hb) is not yet stated or proved.
4. **Atomic-step granularity** (burn-5 r2 N1): `BlocksAtAtomicMT` assumes other threads' accesses to the bytes
   an atomic step writes are ordered by step order; it fails for racy concurrent observers. A run-level
   seqlock consumer must use one atomic step per kernel store (seq-odd, data, seq-even).
6. **Caller evidence** (burn-5 r2 N2): `ThreadRegContinuity` takes `caller : Nat → Option Nat` (the thread an
   atomic step runs for); the register effect of a thread's own syscall is the OS contract (C4).

Non-vacuity (rule 13) is discharged by the two witness modules above; `OrderConsistent.consistent_of_order`
(multi-PE consistency from one global order) is the generic tool.
5. Stage C4 (OSWitness scheduler/futex/thread contract) is out of scope without Doug.
