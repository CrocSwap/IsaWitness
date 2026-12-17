# D2049 witness status for Lane CO's exported statements

Doug's rule D2049: a statement PASS needs a named witness theorem, a concrete state or run that
satisfies ALL of the statement's hypotheses together. This lists every Lane CO statement re-audited by
burn-5-3007 (msg 20261216T235644.581919Z-6536), its witness, or why it is still conditional.

## Witnessed

| statement | witness theorem |
|---|---|
| `MemModelConcurrency.lxsx_run_atomic`, `rmw_no_intervening`, `rmw_reads_co_pred` | `MemModelLLSCWitness.{realizesX, consistent, pair, hnone, llsc_atomic}` |
| `MemModelConcurrency.crossAgentForward_of_atomic_drf` | `MemModelConcurrencyWitness.witness`, `witness_crossAgentForward` |
| `MemModelSeqlockRun.seqlock_run_pass_sail` | `MemModelSeqlockRunWitness.pass` |
| `MemModelSeqlockRun.vdso_seqlock_snapshot` | `MemModelSeqlockRunWitness.snapshot` (and `.proto` for `WriterProtocol`) |
| `MemModelSeqlockRun.vdso_seqlock_snapshot_section` (O6) | `MemModelSeqlockRunWitness.section_snapshot` |
| `MemModelSeqlockRun.conformsRunMTA_of_bar` (W5) | `MemModelSeqlockRunWitness.Bar.conformsBar`, `.conformsRunMTA`, `.exec_runB` |
| `MemModelConcurrency.drf_sc_run` (W2) | `MemModelMPWitness.witness_drf`, `witness_sc` |
| `Bridge.crossAgentForward_of_blocks` (W3) | `MemModelMPWitness.witness_blocks`, `witness_crossAgentForward` |

## Conditional: no witness, blocked on concrete run existence

| statement | missing piece |
|---|---|
| `MemModelStxrFailScoped.stxr_fail_noExplicitWrite`, `stxr_explicitWrite_monitorPassed`, component 1 of `stxrFailPathNoExplicitWriteCT` (W1) | a concrete CT-scope state with a `.ok` run of the STORE form of `execute_aarch64_instrs_memory_exclusive_single` |
| `MemModelRunMT.seqAArch64_memory_of_run_MT` (W3, second half) | `hlog`: cycle logs equal to `__TopLevel` `newEvents` (plus `hobs`, `hside`, `hcov`, `hrange`, `hos`) |
| `MemModelConcurrency.seqAArch64_memory_of_run_weak`, `seqRunMemB_of_crossAgentForward` (W4, = O3) | same Sail-side bundle as above, for N threads |

Why these are blocked (measured on GB10, 2026-12-16):

* Every `.ok` run of the STXR STORE form runs a translation walk, even when the store-exclusive fails.
  The model's `AArch64_IsExclusiveVA` is constant `true`, so `AArch64_ExclusiveMonitorsPass` always
  calls `AArch64_TranslateAddress` before `IsExclusiveLocal`.
* `decide +kernel` cannot evaluate a walk. Two attempts were killed by the 12G memory cap: the full
  `__TopLevel` from `LtbWitness.stC` at 74.7 s, and `__FetchInstr` alone at 57.4 s.
* Main has no symbolic existence theorem for a `.ok` EL0 data-access translation at a concrete state.
  The translation lemmas (`L6ZeroCallClosed`, `L6DcZvaClosed`, `L6AtomicTrace`) take the `.ok` run as
  a hypothesis. The concrete states (W11, `LtbWitness.stC`, `LtbSealWitness.stS`) map one read-only
  code page, so a store-exclusive's write-permission walk faults there.
* No ordinary user cycle is proved to exist at a concrete state. `CardProgress.ProgressQuiet` (D2) is
  an open obligation, and `LtbCt0Witness` says so: run existence is "a separate run-existence fact".

The state-side hypotheses of W1 are satisfiable at `LtbSealWitness.stS` (`dataBacked`, `memOk`), but
the run hypothesis is not dischargeable until one of these lands:

* a concrete state with a writable EL0 data page and a theorem that a data-access walk returns `.ok`
  there (CT / L3A); or
* a D2 progress instance for a load or store form.

Then each W1/W4 witness is about one 60-minute Lane CO piece.
