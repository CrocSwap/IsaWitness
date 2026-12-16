# GB10 L2 Memory Model Conformance Evidence Ledger (C2)

- **Target Lean statement (D1629/D1631)**: Generic L1
  `IsaWitness.Std.MemModel.Conformance.Conforms` instantiated at L2 config
  `IsaWitness.Chip.GB10.MemModel.gb10MemConfig` (and `gb10MixedMemConfig` for mixed-size; no
  Lean `axiom`, no chip-specific statement definitions).
- **L1 specification**: `IsaWitness.Std.MemModel.Cat.Consistent` (EL0 hand port of `herdtools7`
  `7.59` commit `6a13e0317dd86e475fbda7ace20e49509e2060c3`; see `docs/memmodel/HERDTOOLS7-PIN.md`,
  validated 106/106 PASS against `herd7 7.59` in `VALIDATION-V2.md` and `VALIDATION-M3.md`).
- **ID Register Measurement Status**: `COMPLETE` (measured via Linux EL0 MRS emulation on both
  Cortex-A725 and Cortex-X925 cores).
- **Hardware `litmus7 7.59` Campaign Status**: `COMPLETE — 374 test-runs, 512,000,000 hardware
  executions on GB10 silicon, 0 forbidden observations`.

## 1. Hardware Platform Pin & Measured EL0 ID Registers (NVIDIA GB10)

- **Host / Kernel**: `Linux aitopatom-c56d 7.0.0-1019-nvidia #19~24.04.2-Ubuntu SMP PREEMPT_DYNAMIC aarch64`
- **Compiler**: `gcc (Ubuntu 13.3.0-6ubuntu2~24.04.1) 13.3.0` (`-O2 -march=armv8.4-a+rcpc+lse`)
- **Topology**: 20 cores, 2 clusters:
  - Cortex-A725 (`PartNum 0xd87`, r0p1): CPUs `0..4`, `10..14`
  - Cortex-X925 (`PartNum 0xd85`, r0p1): CPUs `5..9`, `15..19`
- **Measured EL0 ID registers** (`taskset -c 0,5,10,15`, identical across both clusters and core
  types except `MIDR_EL1`):

| Register | Cortex-A725 (CPUs 0, 10) | Cortex-X925 (CPUs 5, 15) | Decoded Field(s) | `gb10Variant` Flag |
|---|---|---|---|---|
| `MIDR_EL1` | `0x00000000410fd871` | `0x00000000410fd851` | `0xd87` r0p1 / `0xd85` r0p1 | — |
| `CTR_EL0` | `0x000000009444c004` | `0x000000009444c004` | `DIC=0`, **`IDC=1`** | `dic=false`, `idc=true` (inert in EL0 core) |
| `ID_AA64PFR0_EL1` | `0x0001000100110011` | `0x0001000100110011` | EL0/EL1 AArch64 | — |
| `ID_AA64PFR1_EL1` | `0x0000000000000101` | `0x0000000000000101` | **`MTE=1`** (`MTE_frac=0`, `BT=1`) | `memtag=false` (see note) |
| `ID_AA64ISAR0_EL1` | `0x0021111110212120` | `0x0021111110212120` | `Atomic=2` (`FEAT_LSE`) | `lse=true` (inert in EL0 core) |
| `ID_AA64ISAR1_EL1` | `0x0011101100211002` | `0x0011101100211002` | `LRCPC=2` (`FEAT_LRCPC2`) | `lrcpc=true`, `lrcpc2=true` (inert in EL0 core) |
| `ID_AA64ISAR2_EL1` | `0x0000000000005102` | `0x0000000000005102` | — | — |
| `ID_AA64MMFR0_EL1` | `0x20000111ff000000` | `0x20000111ff000000` | `ExS=0` (Linux EL0-masked view) | `exs=false` |
| `ID_AA64MMFR1_EL1` | `0x0000100000000000` | `0x0000100000000000` | `ETS=0` (Linux EL0-masked; EL1 ETS=1) | `ets2=false`, `ets3=false` (inert in EL0 core) |
| `ID_AA64MMFR2_EL1` | `0x0000000100000000` | `0x0000000100000000` | `AT=1` (`FEAT_LSE2`) | `lse2=true` (inert in EL0 core) |

> **Flag-usage & EL0-masking notes (per Reviewer-2)**:
> - In the current EL0 core `aarch64.cat` port (`Cat.Consistent`), only `mixed`, `exs`, `eis`, and
>   `eos` are read by the model predicates. The remaining flags (`lse`, `lse2`, `lrcpc`, `lrcpc2`,
>   `memtag`, `vmsa`, `ifetch`, `ets2`, `ets3`, `dic`, `idc`) are recorded profile metadata and
>   currently inert in `Cat.Consistent`.
> - `ID_AA64MMFR0_EL1.ExS` and `ID_AA64MMFR1_EL1.ETS` above reflect Linux's sanitized EL0 MRS view
>   (which masks privileged fields; physical EL1 `MMFR1.ETS = 1` = original ETS, still `ets2=false`).
> - `ID_AA64PFR1_EL1.MTE = 1` implements instruction-only `FEAT_MTE` (`IRG`/`ADDG`/`SUBG`/`GMI`),
>   not `FEAT_MTE2` (`MTE >= 2`), so allocation tags and EL0 tag-check faults are absent (`memtag=false`).

## 2. P5 `litmus7 7.59` Hardware Campaign Results on GB10 Silicon

Every run was compiled and executed locally on GB10 with pinned `litmus7 7.59` (`6a13e0317d`,
SHA-256 `3c2017bbd8441182ee58d9ea8bb2d381b7e8ce14a7a92290a0db59c495b05849`) and compared via
`mcompare7 7.59` (`56426f51ff86c38a9920155bbd2330bb995de0e476f8a263bedca9ff7baf4368`) against
`herd7 7.59` (`41daff741d0d8a5d78fc140262e4c5ecb9522b23b59b50438d65dbcee31e2615`).
Total execution counts below are the exact `Positive + Negative` sums recorded in each `.log`
(note: `-a 8` / `-a 4` runs multiple concurrent instances per `-s`/`-r` batch, yielding 2M–4M
executions/test in B1/B2 and 1M–2M executions/test in B3/B4/B5).

| Bucket | Corpus / Scope | Affinity / Cores | Tests | Execs / Test | Total Execs | Forbidden (`+`) | Status |
|---|---|---|---|---|---:|---:|---|
| B1: Standard EL0 | `catalogue/aarch64` | Full GB10 hetero (`-a 8 -affinity random`) | 86 | 2M–4M | 180,000,000 | **0** | PASS |
| B2: Mixed-size EL0 | `catalogue/aarch64-mixed` (`-variant mixed`) | Full GB10 hetero (`-a 8 -affinity random`) | 20 | 2M–4M | 42,000,000 | **0** | PASS |
| B3a: A725-only | `catalogue/aarch64` | Cortex-A725 (`taskset -c 0-4,10`, `-a 4`) | 86 | 1M–2M | 90,000,000 | **0** | PASS |
| B3b: X925-only | `catalogue/aarch64` | Cortex-X925 (`taskset -c 5-9,15`, `-a 4`) | 86 | 1M–2M | 90,000,000 | **0** | PASS |
| B3c: Cross-cluster | `catalogue/aarch64` | A725 <-> X925 (`taskset -c 0-2,5-7`, `-a 4`) | 86 | 1M–2M | 90,000,000 | **0** | PASS |
| B4/B5a: Targeted A725 | LSE/LRCPC + A725 erratum `3711914` (`DSB ST`) | Cortex-A725 (`taskset -c 0-4,10`, `-a 4`) | 5 | 2M | 10,000,000 | **0** | PASS |
| B4/B5b: Targeted Cross | Same 5 LSE/LRCPC + `DSB ST` probes | A725 <-> X925 (`taskset -c 0-2,5-7`, `-a 4`) | 5 | 2M | 10,000,000 | **0** | PASS |
| **Total** | | | **374** | | **512,000,000** | **0** | **PASS** |

- **Erratum `3711914` note**: `SB+dsb.st+dmb.sy` and `MP+dsb.st+dmb.ld` executed 2M iterations each
  pinned to Cortex-A725 CPUs `0-4,10` and 2M iterations cross-cluster with 0 forbidden observations.
- **Weak-memory observation note**: `SB+stlr+ldapr` observed the architecturally allowed LRCPC weak
  outcome `[0:X2=0; 1:X2=0]` on both A725 and cross-cluster runs, confirming live hardware stress.

## 3. Evidence Artifacts & SHA-256 Manifest

All raw logs, `mcompare7` reports, and full SHA-256 hashes are recorded under
`evidence/memmodel/gb10-c2/` (688 KB total; see `evidence/memmodel/gb10-c2/SHA256SUMS`):

- `b1-aarch64-hetero.log` (`04cd574bb895230564d5bc21000899b1db6249fea3533e649e3f19987f17b436`)
- `b2-mixed-hetero.log` (`ffcbb1e72a0b9c683a2795004d14f77fb686bdf76c7a6afd70d08983bf0a153a`)
- `b3a-a725-only.log` (`b098336f8db5928702530f58fbb1815fa7605228ea252fead721559703c2164c`)
- `b3b-x925-only.log` (`cc0fb1e17b511bae72b8cdd7b8b66b9a60f774b731e7c8e02813a05d69f86eb8`)
- `b3c-cross-cluster.log` (`3ec587b6e31fc0028cb81f0e785fa20ac1a2edada472a09f867e7dfb25196d75`)
- `b45-a725-targeted.log` (`13321b506bcad88aee0bd0324331d9a47ebdb7ad2ef555e879be7b4f4a2104b3`)
- `b45-cross-targeted.log` (`dc02154e3fe03c8387e948f723866750d11e91c6082f7051c36bb6bad02e8ac1`)
- Reference logs: `herd-b1-aarch64.log`, `herd-b2-mixed.log`, `herd-b45-targeted.log`
- Comparison reports: `b1-mcompare.txt`, `b2-mcompare.txt`, `b3a-mcompare.txt`, `b3b-mcompare.txt`,
  `b3c-mcompare.txt`, `b45-a725-mcompare.txt`, `b45-cross-mcompare.txt`

## 4. Open D1631 Signed-Diff Cleanup Item

| Item | File | Action | Status |
|---|---|---|---|
| Delete deprecated chip presets from L1 | `IsaWitness/Std/MemModel/Variant.lean:52-65` | Remove `Variant.gb10EL0`, `Variant.gb10EL0Mixed`, and GB10 docstrings (0 remaining uses on `main`; file is C2f-frozen) | OPEN (next signed-diff batch, D1631) |

## 4. Open Signed-Diff Cleanup Batch (C2f-Frozen Docstrings)

- **`IsaWitness/Std/MemModel/Variant.lean` (C2f-frozen `[F]`)**: legacy GB10
  docstring mentions on `Variant.el0Default` / `Variant.gb10` cannot be edited
  without a Doug signed diff under C2f; tracked here for removal in the next
  signed-diff cleanup batch (all callers already migrated to
  `Variant.el0Default` / `Variant.el0Mixed` in `b7b6e4776b`).

## 5. Run-level premises (Doug D1724, option A): O-RunChain and O-OSAtomic

Lean: `Conformance.RunChainObligation`, `Conformance.OSAtomicObligation` (main 81bcee9fa2c), used
by `Release.Export.MemModelRun.seqAArch64_memory_of_run` (main a8bbe66b88a) at the Sail
instantiation (`initMem`, `endMemG`; `endMemG_toIface`: a cycle's end memory is its log's replay).

**What the theorem proves and what it restates (reviewer-2 MED).**
- PROVED per cycle, at run scope, from per-cycle C2 + `HwISA`: `UserCycleSCRun`, i.e. the Sail
  cycle from the hardware's initial state with its start memory is the hardware's run, and a
  cycle's end memory is the replay of its log.
- RESTATED, not proved: the cycle's start memory is the sequential memory `memAt` (O-RunChain),
  and each atomic step satisfies `StepOK` (O-OSAtomic).
- Under option A, the cross-cycle memory evolution stays entirely named. C2 is used per cycle
  only (`ConformsTraceV2` over `CycleOf`), which is exactly the measured claim (§2); there is no
  run-level C2. Option B (`O-LINUX-B.md`) would prove O-RunChain from a multi-agent run-level C2
  plus `BlocksAtBoundaries`.

| Premise | Statement | Evidence class | Evidence | Verdict |
|---|---|---|---|---|
| O-RunChain | In every executed run, each cycle starts from the memory the previous steps left (cycles: the replay of their log; atomic steps: their writes). Equivalently: no external write lands inside a cycle, relative to that cycle's reads (reviewer-2 LOW-1). | source + measurement | Single-threaded deployment (OSWitness `ExecSingleThread`, D1585): no other user thread writes. Kernel writes happen only inside kernel events, which are atomic steps between cycles: the thread is suspended (entry-common.c el0_svc/el0_da; OSWitness SeqAArch64 row, evidence (2)). Environment writes: see the table below; every one is either outside EL0 reads, written at a kernel-event boundary, or read under a seqlock. | NAMED (D1724). FALSE for any location the program reads at EL0 that another agent writes during a cycle with no synchronizing barrier on the read side; such locations must be excluded or routed to option C. |
| O-OSAtomic (Linux) | Every atomic step satisfies the OS contract's step relation: `StepOK := KernelStep ∨ EnvAtomicStep` (OSWitness `Deploy/Premise.lean`). | source + measurement | Kernel source for each kernel event (OSWitness ledgers calls/faults/signals/lifecycle); probes 5a (user-visible state after each step) and 5b (environment writes at word granularity). | NAMED (D1724). The Linux instance of the generic O-OSAtomic. |

**Kernel- and environment-written memory the program reads at EL0** (LOW-1 / boss list). For each
one: whether O-RunChain covers it, and why.

| Location | Written by, and when | EL0 read side | Status |
|---|---|---|---|
| `[vvar]` / vDSO time data | Timekeeping on any CPU, asynchronously (environment) | vDSO `lib/vdso/gettimeofday.c` reads under the seqlock and retries while `seq` is odd or has changed (OSWitness `SeqOdd`, `include/vdso/helpers.h:51-83`); its barriers (`smp_rmb`) order the reads | **NOT COVERED for some cycles (measured, reviewer-2 LOW).** The PROGRAM is protected: a pass that overlaps an environment write is discarded and retried, and the protocol's correctness is named here (proving it is option C). But O-RunChain quantifies over EVERY cycle, including cycles in a discarded pass, and holds for a cycle only if each of its vvar data accesses is single-copy atomic. The pinned vDSO (OSWitness docs/ledger-research/measure/vdso-7.0.0-1019.bin, sha256 37cc48f20a583ec0...) reads vvar data with LDP inside the seqlock section. In `__kernel_clock_gettime`, `x3` = the vvar base (`adr x3, -0x4000`); the sequence is `ldr w5,[x3]` (seq), `dmb ishld`, `ldp x11,x10,[x3,#8]`, `ldp x6,x9,[x3,#32]`, `ldp w4,w8,[x3,#24]`, `dmb ishld`, `ldr w7,[x3]` (vDSO offsets 0x360-0x370; also 0x4c8-0x4cc, 0x584-0x58c, 0x68c-0x694, 0x818-0x820, 0x848). An LDP is two single-copy accesses, so an environment write can land between its halves, and O-RunChain is then FALSE for that cycle. Resolution needs Doug: (a) state O-RunChain for every cycle outside the vDSO seqlock read sections, and cover those passes by the seqlock protocol at the level of the pass (its result equals a pass with no concurrent write); or (b) option C. Until then, O-RunChain is claimed only for runs whose vDSO time reads did not race an update (not observable from the program). **Doug D1738: (a) at Trust unpark.** Reviewer-2's cautions for (a): the pass-level premise must cover the registers a discarded pass leaves (x4-x11 are recomputed; check none is live after the retry loop); the seq reads (ldr w5/w7) are single-copy atomic. |
| rseq `cpu_id_start` / `cpu_id` / `node_id` / `mm_cid` | The kernel, on return to user (`rseq_handle_notify_resume`; OSWitness `linuxRseq`, `silentWith`) | Plain loads (e.g. glibc `sched_getcpu`), no barrier | COVERED as a KERNEL event (b), not an environment write: the write happens before the `ERET` that resumes the thread, so it lies at a cycle boundary (context synchronization). Only the registering thread writes these fields, and the deployment has one thread. |
| Page-table AF/DBM bits | The hardware walker (environment) | None at EL0: page tables are not EL0-mapped; walks are `AK_ttw`, outside the cat port (`Side`) | EXCLUDED from O-RunChain (not an EL0 data read); covered by `Side`'s scope (no stale-TLB or walk-incoherence effects). |
| Re-homed or lazily zeroed pages | The kernel | Any EL0 access to the page faults while the page is unmapped | COVERED as a kernel event (b): the access becomes a fault, and the new contents appear at the return boundary. |
| Any other location written by another agent | — | — | NONE KNOWN for the v1 deployment (single thread, no shared mappings: OSWitness `ExecSingleThread`, MemoryPolicy). A new one must be added here, or routed to option C, before O-RunChain is claimed for it. |
