# The Trust link: what it costs and what it buys (D1722, for Doug; no build)

Builds on `TRUST-LINK.md` (what is justified) and `O-LINUX-B.md` (the run carrier).

**Status: PARKED for the remainder of Phase C (Doug D1724).** Doug already approved the repin at
D1722. It is a re-freeze, because `ISAWITNESS_PIN` in `tools/gates.py` is hash-locked.

## Measured facts
- **OSWitness pins IsaWitness at `d7e620354be`.** That is 141 commits behind main (2026-12-15
  21:39), and before the memory-model bridge existed. The pin appears twice: in `lake-manifest.json`
  and as `ISAWITNESS_PIN` in `tools/gates.py`. `gates.py` is hash-locked
  (`LOCKED_EXTRA` in `tools/spine.lock`), so **a repin is a re-freeze and needs Doug**.
- **`tools/spine.lock` locks 123 files.** Among them: `Deploy/Premise.lean` (`Trust`,
  `SeqAArch64`, `ExecSingleThread`), `Machine/MultiCore.lean` (`SCRun`, `RealRun`),
  `Machine/Boundary.lean` (`SailCycleV42`) and `Standard/Statements.lean` (`SeqViewSound`).
  New files are allowed. Non-spine homes: `Deploy/V1*` and `Standard/V1*` (`is_spine` in
  `gates.py`).
- **`Linux/Ledger/premises.tsv` is not hash-locked.** It has 4 rows, including SeqAArch64, Trust
  and ExecSingleThread.
- **Import cost.** The bridge cone OSWitness would newly import is 41 modules, 144 A725-s in
  total, max 7.7 s per module (`land-store/times.tsv`). That is on top of what the pin already
  builds.

## Theorem shape (OSWitness, new non-spine module `Deploy/V1MemLink.lean`)

    theorem trust_of_memmodel (main) :
        ExecSingleThread O D main → ProjectRun D main → ConformsRunV2 C (ExecutesRun D main) →
        HwISACycles D main → CoveredRun D main → KernelSteps D main → EnvSteps D main →
        Trust O real D tidOf main

The premises:
- `HwISACycles`: `HwISA __TopLevel` holds for every cycle of every projected run (D1684, with
  `Side`).
- `KernelSteps`: every `atomic .kernel` step of the projected run satisfies `KernelStep`
  (the Linux contract).
- `EnvSteps`: every `atomic .env` step satisfies `EnvAtomicStep`.
- With option A, `KernelSteps`, `EnvSteps` and the chaining are replaced by one named run-level
  O-Linux premise.

The spine is untouched. `Trust` keeps its definition, and every end-to-end statement still takes
`Trust`; the new theorem only DERIVES it. No OSWitness → program inversion: it reads the run's own
records.

## The new projection premise (the trust it adds)

    ProjectRun D main := ∀ x, D.Executes x → ∃ R s0, RunTraceOf x R s0

`RunTraceOf x R s0` holds when all of the following hold:
1. `R.init` is `x.init`.
2. `R.steps` lists, in execution order, `main`'s EL0 instructions (one `cycle` each, with its Sail
   event log, its observed read bytes and its pre-state `s0 i`, which is `resetSeeV42` of the
   recorded state), its kernel events (`atomic .kernel`, net bytes) and the environment effects
   (`atomic .env`, net bytes).
3. `x.states main` is the sequence of post-states of `main`'s steps.
4. Each cycle starts from a user-ready state (`UserReadyCycle`). This replaces the earlier
   ".ok ()" clause (reviewer-2 NOTE-2): faulting cycles (demand paging, SVC) are still
   `__TopLevel = .ok ()`, with the exception taken inside Sail, and S3 proves `__TopLevel` never
   errors from a `UserReadyCycle` state. So `.ok ()`, hence `SailCycleV42`, is DERIVED from
   readiness.

The trust it adds: the real execution HAS this step decomposition, with instruction, kernel-event
and environment-effect boundaries, net writes, and register state at each boundary. `RealRun` is
already an abstract record of the execution with `states` at instruction boundaries (D1580), so
the premise refines it. It does not add an observation channel.
- **Evidence class:** definition of execution (as for `RealRun`) + source (kernel step
  boundaries).
- **It is new trust and needs its own ledger row.** Clause 4 is a readiness fact at each cycle
  start, which the Sail model checks; it is not a claim about results.

## Ledger rows that change (`premises.tsv`, not hash-locked)
- **SeqAArch64**: evidence (1), the Arm ARM B2 reading, is replaced by `trust_of_memmodel`
  (proof). Evidence (2), the kernel source, moves to the `KernelSteps` row.
- **Trust**: it stays, as the scope of `D.Executes`. Its note says it is derived, under the
  premises listed below.
- **New rows**: `HwISA` (D1684), `ConformsRunV2` (measurement: the GB10 `litmus7` campaign in
  `GB10-C2-LEDGER.md`, over real multi-agent executions; the row must say it extrapolates from
  litmus-sized windows), `ProjectRun` (definition + source).
  Then either `BlocksAtBoundaries` + `KernelSteps` + `EnvSteps` (option B), or `O-Linux`
  (option A).
- **DESIGN.md `PREMISES`** becomes {ExecSingleThread, ProjectRun, ConformsRunV2, HwISA,
  KernelSteps, EnvSteps}, or the same with O-Linux instead of the last two. That is a design
  text change (Doug), not a lock change.

## Re-freeze or not
- **One re-freeze: the repin** (`tools/gates.py ISAWITNESS_PIN` + `lake-manifest.json`), plus a
  build of OSWitness against IsaWitness main. Any IsaWitness API drift over the 141 commits shows
  up there; this is an unmeasured risk.
- **No other spine file changes** when the link is additive. A re-freeze of
  `Deploy/Premise.lean` is needed only if Doug wants `Trust` redefined as derived.

## Pieces and estimates (≤60 min each)

| # | Piece | A | B |
|---|---|---|---|
| L0 | Repin IsaWitness in OSWitness (manifest + `gates.py`), build, burn review; Doug re-freeze | 45 min | 45 min |
| — | IsaWitness: run carrier + `ConformsRunV2` (B1, B2 of `O-LINUX-B.md`) | 75 min | 45 min (B1; B2 below) |
| — | IsaWitness: multi-agent carrier + `BlocksAtBoundaries` (B2 extra), `linearize`, `obs_chain`, `run_userCycleSCRun` (B3–B6) | — | 240 min |
| L1 | `ProjectRun`, `RunTraceOf`, `ExecutesRun` (non-spine module) | 45 min | 45 min |
| L2 | Per cycle: `SailCycleV42 st.pre st.post` from `UserCycleSCRun` (`.ok`, `resetSeeV42` alignment) | 60 min | 60 min |
| L3 | `SCRun`: option A from the named O-Linux; option B from `memAt` chaining + `KernelSteps`/`EnvSteps` | 45 min | 2 × 60 min |
| L4 | `SeqRunK` + `threadStates`/`userSide` + `Output` assembly → `SeqAArch64` → `Trust` | 60 min | 60 min |
| L5 | Ledger rows, `PREMISES` text, burn-3 review | 30 min | 30 min |
| | **Total** | **~6 h (8 pieces)** | **~11 h (13 pieces)** |

## What it buys, and what stays trusted
- **Buys:** the memory part of every user cycle (reads see the sequential memory; no stale,
  reordered or future values) is PROVED from `aarch64.cat` + C2. This replaces the informal
  Arm ARM reading. With B, the user-side coherence ACROSS cycles is also proved, from the real
  multi-agent C2; only the positions of external writes (`BlocksAtBoundaries`) stay named. With
  A, the whole cross-cycle evolution stays inside the named O-Linux. Without the reviewer-2
  revision (C2 over the linearized trace), B would differ from A only in bookkeeping. `Trust` becomes a theorem over smaller, separately evidenced premises.
- **Stays trusted:**
  - `HwISA`: the core computes Sail's semantics (D1684), with `Side`: no self- or
    cross-modifying code without IC + ISB, and no stale TLB.
  - `ExecSingleThread` (D1585).
  - C2: in A per cycle plus the named O-Linux; in B at run level.
  - `ProjectRun` (new).
  - Kernel events as atomic contract steps.
  - Environment effects as word-granular blocks.
- **Does not buy:** any reduction of ISA-fidelity trust, or multi-thread scope.
