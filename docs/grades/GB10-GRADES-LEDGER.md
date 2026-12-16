# GB10 L2 Security & Fault Grades Evidence Ledger (D1629/D1640)

- **Target Lean config (D1629)**: `IsaWitness.Chip.GB10.Grades.gb10GradeConfig`
  (and `gb10MixedGradeConfig`), with L1 admissibility proofs
  `gb10GradeConfig_admissible` / `gb10MixedGradeConfig_admissible`.
  Per D1629, L2 supplies ONLY configuration values, admissibility proofs, and
  this hardware evidence ledger; all grade statements and predicates live at L1
  (`IsaWitness.Std.Grades.*`).
- **Host / Kernel**: `Linux aitopatom-c56d 7.0.0-1019-nvidia #19~24.04.2-Ubuntu SMP PREEMPT_DYNAMIC aarch64`
- **Silicon Topology**: NVIDIA GB10 (20 cores, 2 clusters):
  - Cortex-A725 (`PartNum 0xd87`, r0p1): CPUs `0..4`, `10..14`
  - Cortex-X925 (`PartNum 0xd85`, r0p1): CPUs `5..9`, `15..19`

## 1. Measured GB10 Hardware Feature Presence

Every boolean field in `gb10GradeConfig` records **hardware feature
implementation** in GB10 silicon (NOT automatic per-process OS opt-in or
user-to-user software mitigation). Measured directly on GB10 via Linux EL0 MRS
emulation (`taskset -c 0,5,10,15`), `/proc/cpuinfo` `Features`, and
`/sys/devices/system/cpu/vulnerabilities/*`:

| Capability | Source Measurement on GB10 | `gb10GradeConfig` Field | Semantics / Runtime Requirement |
|---|---|---|---|
| `FEAT_DIT` | `ID_AA64PFR0_EL1[51:48] = 1` (`0x0001000100110011`), `/proc/cpuinfo`: `dit` | `dit := true` | Feature implemented; `CT1G` requires runtime `PSTATE.DIT = 1#1` in window. |
| `FEAT_SB` | `ID_AA64ISAR1_EL1[39:36] = 1` (`0x0011101100211002`), `/proc/cpuinfo`: `sb` | `sb := true` | Feature implemented; `CT_S0_G` checks `SB` placement at `a+4` and branch targets. |
| `FEAT_BTI` | `ID_AA64PFR1_EL1[3:0] = 1` (`0x0000000000000101`), `/proc/cpuinfo`: `bti` | `bti := true` | Feature implemented. |
| `FEAT_PAuth` | `ID_AA64ISAR2_EL1.APA3 = 5`, `GPA3 = 1` (`0x0000000000005102`), `/proc/cpuinfo`: `paca pacg` | `pac := true` | QARMA3 pointer authentication implemented. |
| `FEAT_SSBS` | `/sys/devices/system/cpu/vulnerabilities/spec_store_bypass`: `Mitigation: Speculative Store Bypass disabled via prctl` | `ssbs := true` | **Feature implemented only** (opt-in per process via `prctl`/seccomp; NOT on by default). `CT_S0_G` requires runtime `PSTATE.SSBS = 0#1` + `CC-GR-SSBS`. |
| `FEAT_CSV2` | `/sys/devices/system/cpu/vulnerabilities/spectre_v2`: `Mitigation: CSV2, BHB` | `csv2 := true` | **Feature implemented only** (kernel BHB covers kernel entry, NOT user-to-user BHB). `CT_S0_G` requires explicit `bhbMitigated` / `CC-GR-BHB`. |
| `FEAT_CSV3` | `/sys/devices/system/cpu/vulnerabilities/meltdown`: `Not affected` | `csv3 := true` | Armv9.2 X925/A725 not affected (EL0 MRS masks `PFR0.CSV3 = 0`). |
| Memory Model | `gb10MemConfig` / `gb10MixedMemConfig` (`docs/memmodel/GB10-C2-LEDGER.md`) | `memConfig` | `litmus7 7.59` campaign: 1M–4M runs/test across 374 test-runs, 0 forbidden (see per-bucket counts in `GB10-C2-LEDGER.md`). |

## 2. Claim Conditions & Grade Evidence Status

Every hardware guarantee outside the Lean architectural model is recorded as an
explicit `CLAIM_CONDITION` (never a Lean `axiom`):

| ID | Grade Family | Category | Status | Scope / Condition |
|---|---|---|---|---|
| `CC-GR-DIT` | **CT1** | `P3` (Vendor Arch Guarantee) | `CLAIM_CONDITION` | Arm ARM `FEAT_DIT` guarantees data-independent timing for DIT-listed instructions while `PSTATE.DIT = 1` on GB10 Cortex-A725/X925. Checked via `CT1G` (`PSTATE.DIT = 1#1` + `isDitWordV2` + `cfg.dit = true`). |
| `CC-GR-CSV2` | **CT-S0 (`v2_bhb`)** | `P3` (Hardware Feature) | `CLAIM_CONDITION` | GB10 implements `FEAT_CSV2` isolating branch-predictor contexts across exception levels / contexts. |
| `CC-GR-BHB` | **CT-S0 (`v2_bhb`)** | `P3` / Deployment | `CLAIM_CONDITION` | Kernel `CSV2, BHB` mitigates kernel entry only, NOT user-to-user BHB; user-space isolation requires explicit BHB-clearing loop or single-tenant process isolation (`checkBhbEntryV2` requiring `CLRBHB` in `CT_S0_V2`). |
| `CC-GR-SSBS` | **CT-S0 (`v4_ssb`)** | `P3` / Deployment | `CLAIM_CONDITION` | GB10 Linux enables `SSBS` only on per-process `prctl` opt-in; any `CT-S0` claim requires runtime `PSTATE.SSBS = 0#1` (enforced by `CT_S0_G`) via `prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0)` or `MSR SSBS, #0`. |
| `CC-GR-SLS-V1` | **CT-S0 (`sls`, `v1_bcb`)** | Decided Software Check | `DECIDED` | Checked on pinned `CodeImage` by `checkSlsAtAddr` (`RET`/`BR`/`BLR`/`ERET` guarded by `SB` at `a+4`) and `checkSpectreV1AtAddr` (`B.cond`/`CBZ`/`CBNZ`/`TBZ`/`TBNZ` guarded by `SB` at both `a+4` and decoded branch target). |
| `CC-GR-CTT` | **CT-T** | `P5` (Empirical Measurement) | `OPEN` | Awaits pinned `dudect` / Welch t-test runs on target binaries with `PSTATE.DIT = 1`, `>= 1,000,000` samples/class, `|t| < 4.5` (`maxAbsTStatMilli < 4500`), raw logs hashed in `evidence/grades/gb10/`. Never claimed as a Lean theorem. |
| `CC-GR-CTP` | **CT-P** | `P5` (Physical Side-Channel) | `NOT_CLAIMED` | Power / EM / acoustic / cache-contention leakage outside model scope; research interface only (`CT_P` excluded from release claims). |
| `CC-GR-FR2` | **FR2** | Model Fault-Injection | `OPEN` | Single-fault (`FaultKind`: `skipInsn`, `regBitFlip`, `flagFlip`, `memBitFlip`, `branchInvert`) corrupt-then-execute obligations are defined at L1 (`FR2_G` in `Interface/Fault.lean`); binary-level FR2 proofs are pending per-target proof campaigns. |
| `CC-TR-UNKNOWN` | **CT0 (two-run rules, D1634)** | `P3` / Modeling Assumption | `CLAIM_CONDITION` | `UNKNOWN` / `IMPLEMENTATION DEFINED` values chosen by hardware are independent of secret data. Lean: `IsaWitness.Std.TwoRun.OraclePublic` (`Base/Interface/TwoRun`, `93d8de53861`); `Std.TwoRun.oraclePublic` shows every `Low` relation builds it in (`choiceState` and `choiceOcc` are public, so both runs draw identical values). Cited by every `Release/Export/TwoRun*` doc. |

## 3. Open Release-Gate Items (MED-V2, D527)

- **L2 `chipCfg` binding (CLOSED in Lean)**: `IsaWitness.Chip.GB10.Grades.GB10ClaimCard`
  mechanically pins `chipCfg := gb10GradeConfig` via `TypedClaimCard`.
- **`specRel` non-triviality check (OPEN for release gate)**: `specRel` is a
  type parameter on `GB10ClaimCard`; the release gate must verify that each
  claim instantiates `specRel` to a named functional-spec definition (not an
  anonymous `fun _ => True` lambda).
