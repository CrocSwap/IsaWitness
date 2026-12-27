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

## 1. Hardware scope

The campaign used GB10 Cortex-A725 and Cortex-X925 cores. The typed chip
configuration is recorded in `IsaWitness.Chip.Interface.GB10Data` and
`IsaWitness.Chip.Interface.GB10`. A kernel can emulate EL0 register reads.
Such observations support claims about that deployment only. To verify
the external EL0 capture, see [the capture instructions](../../inputs/gb10/README.md).
The historical interpretation of the register fields is in this file at
commit `7491de19b`.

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
| B3c: Across core types | `catalogue/aarch64` | A725 <-> X925 (`taskset -c 0-2,5-7`, `-a 4`) | 86 | 1M–2M | 90,000,000 | **0** | PASS |
| B4/B5a: Targeted A725 | LSE/LRCPC + A725 erratum `3711914` (`DSB ST`) | Cortex-A725 (`taskset -c 0-4,10`, `-a 4`) | 5 | 2M | 10,000,000 | **0** | PASS |
| B4/B5b: Targeted, across core types | Same 5 LSE/LRCPC + `DSB ST` probes | A725 <-> X925 (`taskset -c 0-2,5-7`, `-a 4`) | 5 | 2M | 10,000,000 | **0** | PASS |
| **Total** | | | **374** | | **512,000,000** | **0** | **PASS** |

- **Erratum `3711914` note**: `SB+dsb.st+dmb.sy` and `MP+dsb.st+dmb.ld` executed 2M iterations each
  pinned to Cortex-A725 CPUs `0-4,10` and 2M iterations across the two core types with 0 forbidden observations.
- **Weak-memory observation note**: `SB+stlr+ldapr` observed the architecturally allowed LRCPC weak
  outcome `[0:X2=0; 1:X2=0]` on both A725 runs and runs across the two core types, confirming live hardware stress.
- **Core types and clusters**: B3c and B4/B5b ran on CPUs 0-2 and 5-7. By `IsaWitness.Chip.GB10.clusters`
  CPUs 0-9 are all in cluster 0, so these runs cross the two core types and not the two clusters.
  B3a, B3b and B4/B5a each include one CPU of cluster 1 (10 or 15), so they can cross the clusters
  inside one core type. Only B1 and B2, which may use every CPU, can pair the two core types across the
  clusters. No bucket was set up to compare the clusters. The names of the log files
  (`b3c-cross-cluster.log`) are kept.

## 3. Evidence Artifacts & SHA-256 Manifest

All raw logs, `mcompare7` reports, and full SHA-256 hashes are recorded under
the external capture directory (verify from its parent with `sha256sum -c <repo>/evidence/memmodel/C2.sha256`):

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

## 5. Run-level premises

A hardware litmus comparison alone establishes neither memory chaining between
cycles nor atomicity of kernel and environment steps. Each client has to
establish the former and state or discharge the latter for its deployment.
The historical discussion of both premises is in section 5 at commit `7491de19b`.
