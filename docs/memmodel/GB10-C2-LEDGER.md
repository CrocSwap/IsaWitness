# GB10 L2 Memory Model Conformance Evidence Ledger (C2 Stub)

- **Target Lean statement**: `IsaWitness.Chip.GB10.MemModel.C2_GB10SiliconConforms` and
  `IsaWitness.Chip.GB10.MemModel.C2_GB10SiliconConformsMixed` (named `Prop` statements only; no
  Lean `axiom`, per D1589).
- **L1 specification**: `IsaWitness.Std.MemModel.Cat.Consistent` (EL0 hand port of `herdtools7`
  `7.59` commit `6a13e0317dd86e475fbda7ace20e49509e2060c3`; see `docs/memmodel/HERDTOOLS7-PIN.md`).
- **Status**: `PENDING — litmus7 hardware campaign not yet executed`.

## 1. Hardware Platform Pin (NVIDIA GB10)

| Field | Value / Requirement | Status |
|---|---|---|
| SoC / Topology | NVIDIA GB10, 20 cores (10x Cortex-X925 + 10x Cortex-A725, 2 clusters) | Recorded (`IsaWitness.Chip.Interface.GB10`) |
| EL0 Features (`gb10Variant`) | `lse = true`, `lse2 = true`, `lrcpc = true`, `lrcpc2 = true`, `memtag = false` | Recorded (`IsaWitness.Chip.GB10.MemModel`) |
| Kernel / `/proc/cpuinfo` snapshot | Capture `uname -a`, `/proc/cpuinfo`, `lscpu`, boot cmdline alongside run | PENDING |
| Errata cross-check | Cortex-A725 erratum `3711914` (`DSB ST` vs younger loads); `3114823` fixed (r0p1 `REVIDR[0]=1`) | PENDING |

## 2. Required `litmus7` Campaign Buckets

All runs must use `litmus7` built from the pinned `herdtools7 7.59` (`6a13e0317d`) tree and compare
every observed outcome against `herd7 7.59` / `IsaWitness.Std.MemModel.Check.checkConsistent`.

| Bucket | Corpus / Scope | Target | Status |
|---|---|---|---|
| B1: Standard EL0 | `catalogue/aarch64` (86 tests) | 0 forbidden observations across >= 10^6 runs/test | PENDING |
| B2: Mixed-size EL0 | `catalogue/aarch64-mixed` (20 tests) | 0 forbidden observations across >= 10^6 runs/test | PENDING |
| B3: Heterogeneous affinity | Cross-cluster X925 <-> A725 pinning (`-a 20`, `-st`) | 0 forbidden observations on MP/SB/LB/IRIW/WRC/CoRR/RMW | PENDING |
| B4: GB10 feature set | LSE (`CAS`/`SWP`/`LDADD`), LSE2 (16B aligned), LRCPC/LRCPC2 (`LDAPR`/`LDAPUR`/`STLUR`) | 0 forbidden observations | PENDING |
| B5: Erratum `3711914` probe | A725-pinned `DSB ST` + younger load litmus tests | Document whether observed; keep EL0 core unaffected (`DSB ST` scope) | PENDING |

## 3. Required Evidence Artifacts (to close C2)

1. Raw `litmus7` run logs + `mcompare7` / `validate_herd.py` comparison reports under
   `evidence/memmodel/gb10-c2/`.
2. SHA-256 manifest of `litmus7` binary, test corpus, compiler version, and all raw logs.
3. Host metadata snapshot (`uname -a`, `/proc/cpuinfo`, core affinity map, thermal/frequency state).
4. Zero-forbidden-observation summary table signed off against `C2_GB10SiliconConforms` and
   `C2_GB10SiliconConformsMixed`.
