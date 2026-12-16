# Lane CO (D1976): concurrency in the IsaWitness memory model, stages C1-C3

Branch `conc/c1` (worktree gb10 `~/fleet/rw/isaw-conc`). All modules are new (add-only), chip-agnostic
(D1629: the variant is a parameter), std3 axioms only, no sorry / native_decide / opaque / premise axiom.

## What is proved

| Stage | Theorem | Module | Hypotheses (named) |
|---|---|---|---|
| C1.1 | `crossAgentForward_of_blocks` | Bridge/LinearizeMT | `RealizesRunMT`, `BlocksAtBoundariesMT` |
| C1.2 | `obs_chain_cycle_MT`, `run_userCycleSCRun_at_memAt_MT` | Bridge/ObsChainMT | `RealizesRunMT`, `Cat.Consistent`, `CrossAgentForward`, coverage/range, (`Side`) |
| C1.3 | `seqAArch64_memory_of_run_MT` | Release/Export/MemModelRunMT | `ConformsRunMTB` + B6's `hlog`/`hobs`/`hside`/`hcov`/`hrange`/`OSAtomicObligation` |
| C1 | `seqRunMemB_of_crossAgentForward` (generic) | Release/Export/MemModelRunMT | any consistent realisation with `CrossAgentForward` |
| C2.1 | `Atomic.rmw_no_intervening` | Std/MemModel/Atomic | `MultiPEExec`, `WellFormed`, `Cat.Consistent`, `NoPoInterveningWrite` |
| C2.2 | `Atomic.rmw_reads_co_pred` | Std/MemModel/Atomic | same |
| C2.3 | `lxsx_run_atomic` | Release/Export/MemModelConcurrency | `RealizesRunMTX`, `Cat.Consistent`, `NoPoInterveningWrite` |
| C3.1 | `runMT_multiPE`, `runMTX_multiPE` | Release/Export/MemModelConcurrency | realisation only |
| C3.2 | `drf_sc_run`, `local_drf_run` | Release/Export/MemModelConcurrency | `Cat.Consistent`, `DataRaceFree(At)` |
| C3.3 | `crossAgentForward_of_drf` | Release/Export/MemModelConcurrency | `DataRaceFree`, `StepForward R (hb ex)` |
| C3 | `seqAArch64_memory_of_run_DRF` | Release/Export/MemModelConcurrency | WEAK `ConformsRunMT` + program DRF + hb-compatible step order |
| C3.4 | `Seqlock.seqlock_read_snapshot` | Std/MemModel/SeqlockReader | `WellFormed`, `ReadPass`, writer order `WO` acyclic with `ob` |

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

1. **O-StxrFail** (named OPEN, `Bridge/StxrFail`): a failed store-exclusive logs no explicit write,
   stated per function on the failure path (`NoExplicitWrite`). The status register does NOT identify
   failure (`ExclusiveMonitorsStatus ()` is undefined on success), so it cannot be stated on status.
   Discharge plan: closure generator for `NoExplicitWrite` over the `AArch64_ExclusiveMonitorsPass` cone.
2. **Barrier events on runs.** The bridge (`Bridge.Exec.toExec`) has no barrier events, so the vDSO
   reader's `DMB ISHLD` ordering (`Seqlock.ReadPass`) is not derivable on runs yet. Sail does log
   `Event.barrier`. Plan: a barrier-extended N-thread carrier plus a generic lemma that `Cat.ob` is
   preserved by embeddings adding only non-memory events (so `Cat.Consistent` transfers down to the
   memory-only realisation used by C1).
3. **hb-compatible step order.** C3's consumer takes `StepForward R (hb ex)` for every consistent
   realisation. Existence of a thread-order-preserving reordering of a run with this property (topological
   sort of the step-level hb) is not yet stated or proved.
4. **Vacuity witnesses** for the run-level statements (requested by burn-5): need `Cat.Consistent` of a
   concrete `RunEv` execution; plan: decide it on a `Fin n` copy with the existing Bool checker and
   transport along a bijection (same generic embedding lemma as item 2).
5. Stage C4 (OSWitness scheduler/futex/thread contract) is out of scope without Doug.
