# GB10 L2 Security & Fault Grades Evidence Ledger (D1629/D1640)

- **Target Lean config (D1629)**: `IsaWitness.Chip.GB10.Grades.gb10GradeConfig`
  (and `gb10MixedGradeConfig`), with L1 admissibility proofs
  `gb10GradeConfig_admissible` / `gb10MixedGradeConfig_admissible`.
  Per D1629, L2 supplies ONLY configuration values, admissibility proofs, and
  this hardware evidence ledger; all grade statements and predicates live at L1
  (`IsaWitness.Std.Grades.*`).
- **Host / Kernel**: `Linux aitopatom-c56d 7.0.0-1019-nvidia #19~24.04.2-Ubuntu SMP PREEMPT_DYNAMIC aarch64`
- **Silicon Topology**: 20 cores, 2 clusters:
  - Cortex-A725 (`PartNum 0xd87`, r0p1): CPUs `0..4`, `10..14`
  - Cortex-X925 (`PartNum 0xd85`, r0p1): CPUs `5..9`, `15..19`

## 1. Measured GB10 Hardware Capabilities

Measured directly on GB10 silicon via Linux EL0 MRS emulation (`taskset -c 0,5,10,15`),
`/proc/cpuinfo` `Features`, and `/sys/devices/system/cpu/vulnerabilities/*`:

| Capability | Source Measurement on GB10 | `gb10GradeConfig` Field | Notes |
|---|---|---|---|
| `FEAT_DIT` | `ID_AA64PFR0_EL1[51:48] = 1` (`0x0001000100110011`), `/proc/cpuinfo`: `dit` | `dit := true` | Required by L1 `CT1`. |
| `FEAT_SB` | `ID_AA64ISAR1_EL1[39:36] = 1` (`0x0011101100211002`), `/proc/cpuinfo`: `sb` | `sb := true` | Speculation barrier for `CT-S0` (SLS/Spectre). |
| `FEAT_BTI` | `ID_AA64PFR1_EL1[3:0] = 1` (`0x0000000000000101`), `/proc/cpuinfo`: `bti` | `bti := true` | Branch Target Identification. |
| `FEAT_PAuth` | `ID_AA64ISAR2_EL1.APA3 = 5`, `GPA3 = 1` (`0x0000000000005102`), `/proc/cpuinfo`: `paca pacg` | `pac := true` | QARMA3 pointer authentication. |
| `FEAT_SSBS` | `/sys/devices/system/cpu/vulnerabilities/spec_store_bypass`: `Mitigation: Speculative Store Bypass disabled via prctl` | `ssbs := true` | EL0 MRS masks `PFR1.SSBS = 0`; kernel exposes via `prctl`. |
| `FEAT_CSV2` | `/sys/devices/system/cpu/vulnerabilities/spectre_v2`: `Mitigation: CSV2, BHB` | `csv2 := true` | EL0 MRS masks `PFR0.CSV2 = 0`; kernel confirms CSV2 + BHB. |
| `FEAT_CSV3` | `/sys/devices/system/cpu/vulnerabilities/meltdown`: `Not affected` | `csv3 := true` | EL0 MRS masks `PFR0.CSV3 = 0`; Armv9.2 X925/A725 not affected. |
| Memory Model | `gb10MemConfig` / `gb10MixedMemConfig` (`docs/memmodel/GB10-C2-LEDGER.md`) | `memConfig` | 512,000,000 `litmus7 7.59` runs, 0 forbidden. |

## 2. Claim Conditions & Grade Evidence Status

Every hardware guarantee outside the Lean architectural model is recorded as an
explicit `CLAIM_CONDITION` (never a Lean `axiom`):

| ID | Grade Family | Category | Status | Scope / Condition |
|---|---|---|---|---|
| `CC-GR-DIT` | **CT1** | `P3` (Vendor Arch Guarantee) | `CLAIM_CONDITION` | Arm ARM `FEAT_DIT` guarantees data-independent timing for DIT-listed instructions while `PSTATE.DIT = 1` on GB10 Cortex-A725/X925. Not proved in Lean; checked via `CT1` DIT-window invariant + `cfg.dit = true`. |
| `CC-GR-SPEC` | **CT-S0** | `P3` (Vendor / Kernel Mitigation) | `CLAIM_CONDITION` | GB10 silicon + Linux `7.0.0-1019-nvidia` mitigations (`CSV2, BHB`, `meltdown: Not affected`, `SSBS` via `prctl`, `SB` barrier) cover declared hardware-backed `SpecVariant` entries; software-checked variants (e.g. SLS `RET; SB`) are decided on the binary image. |
| `CC-GR-CTT` | **CT-T** | `P5` (Empirical Measurement) | `OPEN` | Awaits pinned `dudect` / Welch t-test runs on target binaries with `PSTATE.DIT = 1`, `>= 1,000,000` samples/class, `|t| < 4.5` (`maxAbsTStatMilli < 4500`), raw logs hashed in `evidence/grades/gb10/`. |
| `CC-GR-CTP` | **CT-P** | `P5` (Physical Side-Channel) | `NOT_CLAIMED` | Power / EM / acoustic / cache-contention leakage outside model scope; no physical lab evidence claimed on GB10. |
| `CC-GR-FR2` | **FR2** | `P5` / Model Fault-Injection | `OPEN` | Single-fault (`FaultKind`: `skipInsn`, `flipFlag`, `corruptReg`, `zeroReg`) proof obligations are defined at L1 (`Interface/Fault.lean`); binary-level FR2 proofs and optional fault-injection evidence are pending per-target proof campaigns. |
