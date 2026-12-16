# C4 design draft: the OS contract that C1-C3 leave open (Lane CO, DRAFT, docs only)

Status: DRAFT. No code, no spine changes. Per the lane brief (Doug D1976), C4 (OSWitness
scheduler/futex/thread contract, VdsoCode law) is out of scope without Doug. This note lists the
named obligations that C1-C3 hand to C4, with the shape each would have to take, so Doug can
decide what to build.

## 1. Obligations handed over by C1-C3 (all named, none assumed silently)

| Obligation | Where stated | Consumer that needs it | What the OS side must show |
|---|---|---|---|
| `OSAtomicObligation StepOK` | `Interface/Run` (B), used by `MemModelRunB`/`RunMT` consumers | every run consumer | each atomic OS/env step's byte writes are what `StepOK` (OSWitness `KernelSteps`/`EnvSteps`) allows |
| `ThreadRegContinuity R thr caller` | `Release/Export/MemModelRunMT` | per-thread reading of `seqAArch64_memory_of_run_weak` | between two consecutive cycles of a thread, its registers are unchanged unless an atomic step runs on its behalf (`caller k = some t`); across its own syscall, registers change per the syscall ABI |
| N1: one atomic step per kernel store | `BlocksAtAtomicMT` docstring | `BlocksAtAtomicMT(B)` credibility, the seqlock consumers | the kernel's updates visible to user threads (vvar/vDSO data, futex words) are split into one atomic step per single-copy-atomic store, in the order the kernel issues them |
| `WriterProtocol v ex ws rd` | `Release/Export/MemModelSeqlockRun` | `vdso_seqlock_snapshot` | the timekeeping writer: (1) only the kernel writes vvar data/seq; (2) seq becomes odd (a later seq store) before any data store after an even seq value |
| VdsoCode placement | run hypotheses of `seqlock_run_pass_sail`/`vdso_seqlock_snapshot` | the vDSO consumer | the pinned vDSO bytes (`VdsoAnchor`: build-id, base, loop offsets) decode to `LDR seq; DMB ISHLD; LDP data; ...; DMB ISHLD; LDR seq` (barrier cycles strictly between the reads) |
| `ExtToWrites` for the reader's reads | `Interface/Seqlock` | seqlock theorems | the reader thread does not write the seqlock locations (vvar is mapped read-only to user) |
| `ConformsRunMTBarSail` | `Release/Export/MemModelSeqlockRun` | all C1-C3 run consumers (implies `ConformsRunMTA`) | chip-side (C2 ledger), not OS; listed for completeness |
| O-StxrFail | `Bridge/StxrFail` | `lxsx_run_atomic` (C2.3) | model-side (Sail), not OS; open, see CONCURRENCY-C1-C3.md |

## 2. Proposed shapes (for Doug's decision)

### 2.1 Thread/scheduler contract
- A run of the OS is `SailRunB` plus `thr : Nat → Nat` (user thread of each cycle) plus
  `caller : Nat → Option Nat` (whose behalf each atomic step runs on). OSWitness would own the
  relation `ExecutesRunOS R thr caller` that produces both maps from its scheduler model.
- The contract is three clauses:
  (a) continuity (`ThreadRegContinuity`);
  (b) syscall effect: for an atomic step `k` with `caller k = some t`, the next cycle of `t`
  starts from `SyscallABI (regs before) (kernel result)`, where only x0 and the
  ABI-clobbered registers change and PC moves past the SVC;
  (c) atomicity per N1.
- This is a spine add (a new obligation type in OSWitness), hence out of scope without Doug.

### 2.2 Futex
- C3 gives `local_drf_run`: user-event DRF implies SC for user threads. A futex-based mutex gives
  DRF only if FUTEX_WAIT/FUTEX_WAKE order the lock word's accesses as acquire/release.
- Shape: a futex call is an atomic OS step on behalf of the caller (`caller k = some t`). Its
  memory effect on the futex word is one atomic step (N1), and it is followed by a
  `syncEdge`-equivalent ordering: a WAKE step happens-before the woken thread's next cycle.
- This needs an extension of `DRFSC.hb` with OS-step edges (`osSync`), proved sound against the
  boundary premise. `BlocksAtAtomicMT` already orders atomic steps with every other step, so
  `osSync` ⊆ (ob ∪ atomic boundary order)+ should follow. That is the first lemma to try if Doug
  approves.

### 2.3 VdsoCode law
- Statement: for the pinned vDSO (`VdsoAnchor` fixed by build-id), every user cycle whose PC
  lies in a seqlock loop range executes the instruction at that offset. The loop has the
  `LDR/DMB/LDP/DMB/LDR` cycle structure required by `vdso_seqlock_snapshot`.
- Discharge route: decode the pinned bytes with the Sail decoder (the bytes are already in
  `OSWitness/docs/ledger-research/measure/vdso-7.0.0-1019.bin`), giving `runBars` = `dmbLd` at the
  barrier offsets by `rfl` on the decoded log. Only the instruction-to-log step needs Sail
  `__TopLevel` runs, which B1-B6 already relate (`hlog`).

## 3. What is NOT proposed
- No kernel-internal correctness (the kernel is trusted per OSWitness; only its contract
  is stated).
- No change to C1-C3 statements: every obligation above is already a named hypothesis, so C4
  only discharges hypotheses. It never edits the landed theorems.
