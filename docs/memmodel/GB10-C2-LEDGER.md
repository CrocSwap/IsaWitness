# GB10 L2 Memory Model Conformance Evidence Ledger (C2)

- **Target Lean statements**: `IsaWitness.Chip.GB10.MemModel.C2_GB10SiliconConforms` and
  `IsaWitness.Chip.GB10.MemModel.C2_GB10SiliconConformsMixed` (named `Prop` statements only; no
  Lean `axiom`, per D1589).
- **L1 specification**: `IsaWitness.Std.MemModel.Cat.Consistent` (EL0 hand port of `herdtools7`
  `7.59` commit `6a13e0317dd86e475fbda7ace20e49509e2060c3`; see `docs/memmodel/HERDTOOLS7-PIN.md`).
- **ID Register Measurement Status**: `COMPLETE` (measured via Linux EL0 MRS emulation on both
  Cortex-A725 and Cortex-X925 cores).
- **Hardware `litmus7` Campaign Status**: `PENDING — starting in P5 (ax-model-ws10)`.

## 1. Hardware Platform Pin & Measured EL0 ID Registers (NVIDIA GB10)

- **Host / Kernel**: `Linux aitopatom-c56d 7.0.0-1019-nvidia #19~24.04.2-Ubuntu SMP PREEMPT_DYNAMIC aarch64`
- **Topology**: 20 cores, 2 clusters:
  - Cortex-A725 (`PartNum 0xd87`, r0p1): CPUs `0..4`, `10..14`
  - Cortex-X925 (`PartNum 0xd85`, r0p1): CPUs `5..9`, `15..19`
- **Measured EL0 ID registers** (`taskset -c 0,5,10,15`, identical across both clusters and core types except `MIDR_EL1`):

| Register | Cortex-A725 (CPUs 0, 10) | Cortex-X925 (CPUs 5, 15) | Decoded Field(s) | `gb10Variant` Flag |
|---|---|---|---|---|
| `MIDR_EL1` | `0x00000000410fd871` | `0x00000000410fd851` | `0xd87` r0p1 / `0xd85` r0p1 | — |
| `CTR_EL0` | `0x000000009444c004` | `0x000000009444c004` | `DIC=0`, **`IDC=1`** | `dic=false`, **`idc=true`** |
| `ID_AA64PFR0_EL1` | `0x0001000100110011` | `0x0001000100110011` | EL0/EL1 AArch64 | — |
| `ID_AA64PFR1_EL1` | `0x0000000000000101` | `0x0000000000000101` | **`MTE=1`** (`MTE_frac=0`, `BT=1`) | **`memtag=false`** (see note below) |
| `ID_AA64ISAR0_EL1` | `0x0021111110212120` | `0x0021111110212120` | `Atomic=2` (`FEAT_LSE`) | `lse=true` |
| `ID_AA64ISAR1_EL1` | `0x0011101100211002` | `0x0011101100211002` | `LRCPC=2` (`FEAT_LRCPC2`) | `lrcpc=true`, `lrcpc2=true` |
| `ID_AA64ISAR2_EL1` | `0x0000000000005102` | `0x0000000000005102` | — | — |
| `ID_AA64MMFR0_EL1` | `0x20000111ff000000` | `0x20000111ff000000` | `ExS=0` | `exs=false` |
| `ID_AA64MMFR1_EL1` | `0x0000100000000000` | `0x0000100000000000` | `ETS=0` (EL0 view; EL1 ETS=1) | `ets2=false`, `ets3=false` |
| `ID_AA64MMFR2_EL1` | `0x0000000100000000` | `0x0000000100000000` | `AT=1` (`FEAT_LSE2`) | `lse2=true` |

> **MTE note (`ID_AA64PFR1_EL1.MTE = 1`)**: Per Arm ARM, `MTE = 1` implements instruction-only
> `FEAT_MTE` (`IRG`/`ADDG`/`SUBG`/`GMI` tag manipulation in registers), **not** `FEAT_MTE2`
> (`MTE >= 2`), which is required for allocation tag storage (`STG`/`LDG`), `Tag & M` memory
> events, and EL0 tag-check faults. Accordingly, `/proc/cpuinfo` does not advertise `mte`
> (`HWCAP2_MTE`), and `aarch64.cat`'s `memtag` variant (`Tag-obs`, `Tag & M`) is `false` at EL0
> on GB10.

> **IDC correction**: Measured `CTR_EL0` has bit 28 `IDC = 1` (`DIC = 0`) on both core types;
> `gb10Variant` was updated to set `idc := true` (with `dic := false`).

- **Errata cross-check**: Cortex-A725 erratum `3711914` (`DSB ST` vs younger loads); `3114823`
  fixed in r0p1 `REVIDR[0]=1` (per `IsaWitness/Chip/Interface/GB10.lean`).

## 2. Required `litmus7` Campaign Buckets

All runs must use `litmus7` built from the pinned `herdtools7 7.59` (`6a13e0317d`) tree and compare
every observed outcome against `herd7 7.59` / `IsaWitness.Std.MemModel.Check.checkConsistent`.

| Bucket | Corpus / Scope | Target | Status |
|---|---|---|---|
| B1: Standard EL0 | `catalogue/aarch64` (86 tests) | 0 forbidden observations | PENDING |
| B2: Mixed-size EL0 | `catalogue/aarch64-mixed` (20 tests) | 0 forbidden observations | PENDING |
| B3: Heterogeneous affinity | Cross-cluster X925 <-> A725 + A725-only + X925-only | 0 forbidden observations | PENDING |
| B4: GB10 feature set | LSE (`CAS`/`SWP`/`LDADD`), LSE2, LRCPC/LRCPC2 (`LDAPR`/`LDAPUR`/`STLUR`) | 0 forbidden observations | PENDING |
| B5: Erratum `3711914` probe | A725-pinned `DSB ST` + younger load litmus tests | Document whether observed | PENDING |

## 3. Required Evidence Artifacts (to close C2)

1. Raw `litmus7` run logs + `mcompare7` comparison reports under `evidence/memmodel/gb10-c2/`.
2. SHA-256 manifest of `litmus7` binary, test corpus, compiler version, and all raw logs.
3. Host metadata snapshot (`uname -a`, `/proc/cpuinfo`, measured ID registers).
4. Zero-forbidden-observation summary table signed off against `C2_GB10SiliconConforms` and
   `C2_GB10SiliconConformsMixed`.
