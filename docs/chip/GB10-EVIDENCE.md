# GB10 chip evidence (restored)

Restored from IsaWitness `666d0da4f` (`chip/EVIDENCE.md`, wmm-1, 2026-12-05), which is not on
main. Boss directive 2026-12-16 23:32Z. This file is docs only, with no Lean. Part 1 is the
restored text, unchanged. Part 2 checks each of its rows against the chip profile on main: the generated values
(`IsaWitness/Chip/Interface/GB10Data.lean`, generator commit `a272a79b0`) and the hand-written
assembly that uses them (`IsaWitness/Chip/Interface/GB10.lean`). It also checks them against the root
boot-log read of 2026-12-16 (boss docs `evidence-root-cpufeatures-2026-12-16.txt`). Part 3 is the
FEATURE-SOURCES section. The original `FEATURE-SOURCES.md` was never committed anywhere.

Part 1 names several things that are **not on IsaWitness main**: `GB10.VheWitness`,
`scripts/vhe-witness-premise-report.sh`, `chip/scripts/probe-el0-mode.c`, `gen/GenGB10Data.lean`
(the generator itself; `GB10Data.lean` cites it), the R3 evidence packet
(`input-manifest.json`), and the archived client paths. These are evidence
records only, and no theorem on main depends on them.

---

# Part 1: restored text

## GB10 profile evidence

The profile covers the observed 20-PE GB10 cohort. `GB10.Data` was generated
from the source-backed cohort profile and the deployment feature table.
Evidence here identifies those inputs and subsequent corrections. The chip
profile and its theorems have no dependency on captures.

### Core identity, features and implementation parameters

- The physical identity is Cortex-A725 r0p1 on PEs 0–4 and 10–14
  (MIDR `0x410fd871`, REVIDR `0x1`) and Cortex-X925 r0p1 on PEs 5–9 and 15–19
  (MIDR `0x410fd851`, REVIDR `0x0`). MIDR, REVIDR and AIDR come from
  `/sys/devices/system/cpu/cpu*/regs/identification/`. The original
  `live-observations.json` SHA-256 is
  `dd33f8db3db5ee48f1b0499a487875f467a8657f931c976b5d2cb5e2c24138a8`.
  The MPIDR mask covers affinity fields, cross-checked between the enabled
  ACPI MADT GICC records and the CPU affinity lines in the boot log.
- Both core types implement physical addresses up to 40 bits
  (`ID_AA64MMFR0_EL1.PARange=2`). The X925 source is TRM
  `102807_0001_05_en`, text lines 24629–24631. The A725 source is TRM
  `107652_0001_04_en`, text lines 25073–25075. These rows describe physical
  PEs. EL0 ID reads can be sanitized by Linux.
- `ID_AA64PFR0_EL1.RME[55:52]` and `ID_AA64PFR1_EL1.SME[27:24]` are
  zero on both core types. The X925 TRM text ranges are 22951–22953 and
  23163–23165. The A725 ranges are 23538–23540 and 23721–23723. For
  `ID_AA64ISAR2_EL1.CSSC[55:52]`, the X925 TRM shows zero at 24395–24398,
  and the A725 TRM Table A-277 gives RES0 for [63:28]. The text SHA-256s
  are `40dd87af5de2e9abcd6b7a2ab7721c30f23a9bb1dcbe01b29c091e1f1de43b83`
  (X925) and `dd8bf299c230b5eabed5ce9632f85a694bb9ca1330cc0a6bc2547e955c4a691e`
  (A725). [X925 TRM](https://developer.arm.com/documentation/102807/0001/) ·
  [A725 TRM](https://developer.arm.com/documentation/107652/0001/)
- Both core types lack Guarded Control Stack. For X925 the PFR1 table
  gives `GCS[47:44] = 0b0000` (TRM text lines 23140–23142).
  On A725, `GCS[47:44]` lies in the PFR1 RES0 slice [63:36]
  (TRM Table A-261, text line 23711). The masked physical ID row records
  zero in this slice, and `gb10_no_gcs` exposes the feature result for a
  matching model state. [X925 TRM](https://developer.arm.com/documentation/102807/0001/) ·
  [A725 TRM](https://developer.arm.com/documentation/107652/0001/)
- Maximum SVE vector length is 128 bits on both core types, from the
  `maxSVE / 20-CPU-ratified-cohort / 20261116T1805Z-ratification` record.
  Its evidence SHA-256s are
  `39129732c72916ed2fef53097426132f473810c811bbae3f8a3beaaf9f0b140c` and
  `bd05f3942a19c7df75221c3123823c24ff52d27696c55de255add6a9cbe3ef7a`.
  SME's absence leaves its maximum vector length unavailable.
- The source-backed cohort profile records per-feature provenance, cache
  geometry and TLB organization. See `FEATURE-SOURCES.md` and
  `input-manifest.json` in the GB10 profile R3 evidence packet, and the
  generator input list below for the exact profile evaluated.

The running `7.0.0-1019-nvidia` kernel has `CONFIG_ARM64_GCS=y`.
On 2026-12-04 the AArch64 process reported `getauxval(AT_HWCAP) = 0xefffffff`,
with `HWCAP_GCS` (bit 32) clear. The read-only
`prctl(PR_GET_SHADOW_STACK_STATUS, &status, 0, 0, 0)` returned `EINVAL`.
The ARM64 implementation returns that error when the system lacks GCS.
On hardware with GCS support, Linux maps the per-thread enable flag to
`GCSCRE0_EL1.{nTR,RVCHKEN,PCRSEL}`. Hardware absence discharges the
branch premise independently of the contents of the model's GCS control
and pointer fields.
[Linux GCS ABI](https://www.kernel.org/doc/html/v7.0/arch/arm64/gcs.html) ·
[Linux v7.0 status implementation](https://github.com/torvalds/linux/blob/v7.0/arch/arm64/mm/gcs.c#L220) ·
[Ubuntu kernel source package](https://launchpad.net/ubuntu/+source/linux-nvidia-7.0/7.0.0-1019.19~24.04.2)

### Debug, PMU and zero-block implementation parameters

Both cores implement six breakpoints, four watchpoints and two
context-aware breakpoints. The physical `ID_AA64DFR0_EL1` mask covers
BRPs, WRPs and CTX_CMPs. The X925 TRM table A-297, text lines
23538–23552, and the A725 TRM table A-265, text lines 24056–24081,
give the same counts.

Both cores report `DCZID_EL0.BS = 4`, a 64-byte DC ZVA block. Table
A-329 of the X925 TRM and table A-298 of the A725 TRM give this field.
The mask covers BS. DZP is governed by access controls.

The TRMs list PMU event-counter integration options `[6, 31]`
for X925 (table A-335, text lines 26441–26450) and `[6, 20]`
for A725 (table A-214, text lines 19458–19467). The exact physical
choice on GB10 remains unavailable. Every documented option
satisfies the model's bound of 31 counters.
[X925 TRM](https://developer.arm.com/documentation/102807/0001/) ·
[A725 TRM](https://developer.arm.com/documentation/107652/0001/)

### Deployment premises

Kernel configuration, host masks and virtualization witnesses belong to a
separate deployment review. The historical discussion appears at this path
in commit `7491de19b`. A chip profile alone cannot establish those values.

### MPAM on GB10

The stock `7.0.0-1019-nvidia` config enables `CONFIG_ARM64_MPAM`,
`CONFIG_ACPI_MPAM`, and `CONFIG_ARM64_MPAM_DRIVER`. On the running
host, `/sys/firmware/acpi/tables` lists no MPAM table,
`/proc/self/mountinfo` lists no resctrl mount, and
`/proc/self/cpu_resctrl_groups` reports empty resource and monitor groups.
These observations describe the GB10 boot with the pinned configuration
SHA-256 above.

In the exact kernel, `acpi_mpam_count_msc` returns zero when the MPAM
table lookup fails. `mpam_msc_driver_init` then returns before registering
the MSC driver. The scheduling key starts false in
`arch/arm64/kernel/mpam.c` and is enabled by `mpam_enable_once` only
after driver setup and successful resctrl initialization. The ordinary
thread-switch path skips MPAM writes while that key is false.
[Exact ACPI table lookup](https://git.launchpad.net/~canonical-kernel/ubuntu/+source/linux-nvidia/+git/noble/tree/drivers/acpi/arm64/mpam.c?id=ae07646a606b3f18707246b0762464452cb40cbe) ·
[Exact driver activation](https://git.launchpad.net/~canonical-kernel/ubuntu/+source/linux-nvidia/+git/noble/tree/drivers/resctrl/mpam_devices.c?id=ae07646a606b3f18707246b0762464452cb40cbe)

When the CPU MPAM capability is enabled after the firmware check,
`cpu_enable_mpam` sets `regval` to zero on this path. Its
`MPAM0_EL1` write sets the data and instruction PARTID and PMG fields
to zero. The CPU power-management restore path writes the per-CPU
current value, which starts at zero. The boot source gives the
programmed default for `DefaultMpamDataSelectors` at a kernel-initialized
EL0 endpoint. Firmware enable and the privileged register contents
remain explicit inputs to the model. The VHE EL2 setup also clears
`MPAMHCR_EL2` when `MPAMIDR_EL1.HAS_HCR` is set.
[Exact CPU feature initialization](https://git.launchpad.net/~canonical-kernel/ubuntu/+source/linux-nvidia/+git/noble/tree/arch/arm64/kernel/cpufeature.c?id=ae07646a606b3f18707246b0762464452cb40cbe) ·
[Exact CPU power-management restore](https://git.launchpad.net/~canonical-kernel/ubuntu/+source/linux-nvidia/+git/noble/tree/arch/arm64/kernel/mpam.c?id=ae07646a606b3f18707246b0762464452cb40cbe) ·
[Exact VHE EL2 initialization](https://git.launchpad.net/~canonical-kernel/ubuntu/+source/linux-nvidia/+git/noble/tree/arch/arm64/include/asm/el2_setup.h?id=ae07646a606b3f18707246b0762464452cb40cbe)

`gb10_vhe_default_mpam` computes NonSecure PARTID and PMG zero for
both ordinary and SIMD/FP data accesses. The VHE HCR disables the EL0
virtual mapping and guest PARTID override. SME is absent on both core
types, so the SIMD/FP path uses the ordinary data selectors. The result
holds for every value of the other MPAM banks, with the programmed
`MPAM0_EL1` data selectors required in the enabled case. Raw register
agreement for liftability is a caller's configuration-frame input.

### Memory map

| Region | GB10 physical address | Evidence |
| --- | --- | --- |
| Early RAM | 21 NonSecure ranges in `memoryMap` | `boot-dmesg.txt`, early memory map lines 50–70 |
| Interrupt distributor | base `0x06800000` | MADT GICD record at `APIC+0x66c` |
| Interrupt redistributors | `0x06880000` through `0x06d7ffff` | MADT GICR record at `APIC+0x684`, length 5 MiB |
| Interrupt translation service | `0x06840000` through `0x0685ffff` | `boot-dmesg.txt`, ITS mapping at line 127 |
| Serial console | base `0x16a00000` | SPCR GAS address at offset `0x2c`, corroborated by `boot-dmesg.txt` line 34 |

The SHA-256s are `5e902f4bc9235fbbff53850a191585bd4e089e5fdeb71be9e62dccfe924cabef`
(MADT), `18bb88b0d04ebb20d5c254acf63728c8c94cb3f4d49fe2b78bc8602fddd09c87`
(SPCR) and `2591d00cafd5a0f65bf319f9222a3e85c10c5c344a4788f9ca5b529e22d28fee`
(boot log). The GICD and UART rows record base addresses. The
`ChipDeviceAt` predicate checks their containing 64 KiB pages. The
model's two device pages begin at `0x2c000000` and `0x3c000000`, from
Sail's `GIC_BASE` and `UART_BASE`.

### Firmware

Decision 242 ratified four deployment rows for firmware-controlled
`SCR_EL3`. NS (bit 0) and RW (bit 10) are set, and EEL2 (bit 18) and NSE
(bit 62) are clear. NS and RW are inferred from the NonSecure AArch64 EL2
boot. EEL2 is the ratified firmware-default row. NSE is clear in the
absence of RME. The 2026-11-23 `IrqNotToEL3` decision ratified IRQ
(bit 1) clear. The resulting mask is `0x4000000000040403` with value
`0x401`. The signed r4f-c word `0x30501` is tagged MODEL-WITNESS-CHOICE.
Its HCE, APK and API bits have no firmware row here.

### Errata

- Cortex-X925 r0p1 is affected by Arm 4193781. The pinned Linux
  `arm64_repeat_tlbi_list` includes all X925 revisions, and
  `ARM64_ERRATUM_4118414` selects the repeat-TLBI workaround for this
  erratum. The X925 speculative-AT and break-before-make classes remain
  undecided without a complete X925 errata notice. [Pinned Linux CPU list](https://github.com/torvalds/linux/blob/007722b8211f7b34fdf21b1e6a9c32497633ea29/arch/arm64/kernel/cpu_errata.c) ·
  [Pinned Linux Kconfig](https://github.com/torvalds/linux/blob/007722b8211f7b34fdf21b1e6a9c32497633ea29/arch/arm64/Kconfig)
- **GB10 v1 named residual `x925SpeculativeAt`.** The speculative-AT
  class remains undecided on every X925 PE because the corpus lacks a
  complete Cortex-X925 errata notice. The L2 premise report lists the
  residual for the deployment TLB contract. The X925
  break-before-make classification stays post-release.
- Cortex-A725 errata notice SDEN-2832921 issue 12 covers r0p0–r0p2. Its
  complete errata table contains no repeat-TLBI, speculative-AT or BBM
  erratum. GB10's A725 r0p1 REVIDR[0]=1 marks 3114823 fixed. Erratum
  3711914 applies to r0p1 and concerns DSB ST ordering of younger loads.
  Its boot-time workaround status is unknown. The current proofs carry
  no dependency on the workaround. [Arm SDEN-2832921, issue 12](https://documentation-service.arm.com/static/6a7f02ceade024537d64810f)

### Generated data provenance

The original extraction packet has manifest SHA-256
`c3a4e6334c7dc00dbb4882dab99c668784617e9f458a5b220aa84e555838e722`.
`GenGB10Data.lean` evaluated these inputs and checked consistent masked
ID observations, PE ordering, per-type erratum rows and NonSecure boot
map space before emitting the values.

| Input module | Olean SHA-256 |
| --- | --- |
| ArmCertV1.Machine.GB10 | `8dec563b3d0bbc4b8a8ba385bd2b07d1ab57e03b7ec18241518c166c2ffab968` |
| ArmCertV1.Machine.Profile | `ec9156992c0ad78245dd24191c3d843e9aa7a6765432a34489f6c10ffb02a75f` |
| Gb10LinuxDeploymentV2 | `41d5a2f7ecab87d1cec293905d07dd5833510f37c0b3924d78e3323c718b1b39` |
| FamilyStaticInputs | `f5adcf426133ffef206250a397a3b898ed93be1c6dea0378d15535e3f80bf77e` |
| R4fAdmissionChecks | `60401661eec1736a360250613d77b7bc2ca1d24d8e93ca3a59e76599559c4830` |

### Multicore and coherence

Linux reports a single package, with physical cluster CPU lists 0–9
and 10–19. Each cluster shares one L3, and each PE has private L1
instruction/data and L2 unified caches. The live check on
`7.0.0-1019-nvidia` read `topology/cluster_cpus_list` and
`cache/index*/{level,type,coherency_line_size,shared_cpu_list}` for all
20 CPUs. Every reported cache line is 64 bytes. The pinned cache inputs
are `PPTT` (SHA-256
`27a03b81cb8fbe6a078a3d3c0d5d8b7e1c76d10a5e3057900d3057e8a9dd9044`)
and `cache-topology.json` (SHA-256
`95354ded69a74a5a09bc772bcd685cb1925f60001a58c2fd8c6e49e0305c92db`).

An unprivileged `MRS CTR_EL0` probe run once per PE under `taskset` on
2026-12-04 returned `0x9444c004` in every process, with `sched_getcpu()`
confirming the pin before and after the read. ERG[23:20] and
DminLine[19:16] are both 4, or 64 bytes. X925 TRM 25905–25912 matches
both fields. A725 TRM 26336–26343 gives implementation-defined reset
values and documents encoding 4. Linux's comparison is strict on both
fields (pinned `vendor-cpufeature.c` 522–528 and 1370–1375,
SHA-256 `5c3a23ca59f83eab80329f5272a091f4a91dcaee467606c9e27831b01b7a0703`).
All 20 CPUs were brought online with no CTR variation warning in the
recorded boot log. These facts ground the two physical masked fields.

The inner- and outer-shareability assignments are undecided. The PPTT
and shared-cache membership identify physical clusters. NVIDIA's
coherent system-memory description does not specify the scope of Arm
inner-shareable broadcasts between the clusters.
[NVIDIA DGX Spark specifications](https://www.nvidia.com/en-us/products/workstations/dgx-spark.html)

Both cores implement LSE, LSE2, LRCPC and LRCPC2. The X925 feature table
lines 1474, 1548 and 1578–1579 and the A725 feature table lines 1328,
1416 and 1436–1437 identify those versions. Their
`ID_AA64ISAR0_EL1.Atomic[23:20]` fields are 2 (X925 24040, A725 24538).
Their `ID_AA64ISAR1_EL1.LRCPC[23:20]` fields are 2 (X925 24251, A725
24737), which excludes LRCPC3. Their `ID_AA64MMFR1_EL1.ETS[39:36]`
fields are 1 (X925 24754, A725 25207), which encodes FEAT_ETS and
excludes FEAT_ETS2. Sail represents FEAT_ETS2 in its feature enum and
has a generic default initializer which sets it true
(`ArmFull/Fn/M0150.lean`). GB10 membership follows the physical
register row. [Arm's MMFR1 encoding](https://support.arm.com/documentation/111107/2026-09/AArch64-Registers/ID-AA64MMFR1-EL1--AArch64-Memory-Model-Feature-Register-1)

---

# Part 2: row-by-row check against main

`X` is `implementedX925` and `A` is `implementedA725` (GB10Data); `GB10.lean` rows are marked. `dec` is `decidedTable`. `none` means
undecided.

| Part 1 row | Main value (`GB10Data.lean`) | Result |
| --- | --- | --- |
| PE map: A725 on PEs 0–4 and 10–14, X925 on PEs 5–9 and 15–19 | `x925ByPe` | MATCH |
| MIDR `0x410fd871` / REVIDR `0x1` (A725), MIDR `0x410fd851` / REVIDR `0x0` (X925) | `idRows` and `peIds`, all 20 PEs | MATCH |
| AIDR from sysfs | `idRows` `.aidr` value `0x0` on all PEs (Part 1 gives no value) | value not in Part 1 |
| MPIDR mask covers the affinity fields | `.mpidr` mask `0xff00ffffff` (Aff3, Aff2, Aff1, Aff0) | MATCH |
| PARange = 2, 40-bit PA | `.aa64mmfr0` mask `0xf` value `0x2`; `physicalAddressBits = 40` (both cores) | MATCH |
| RME, SME and CSSC zero | `FEAT_RME`, `FEAT_SME`, `FEAT_CSSC` false (X, A); RME and SME also false in `dec`; CSSC `none` in `dec` | MATCH (feature rows) |
| GCS absent | `FEAT_GCS` false (X, A, dec) | MATCH |
| Max SVE VL 128; SME VL unavailable | `maxSveVectorBits = 128`; `maxSmeVectorBits = none` | MATCH |
| Masked physical ID rows: PFR0.RME = 0; PFR1.GCS and SME = 0; ISAR0.Atomic = 2; ISAR1.LRCPC = 2; ISAR2.CSSC = 0; DFR0 BRPs/WRPs/CTX_CMPs 6/4/2; DCZID.BS = 4; CTR ERG/DminLine = 4/4 | `GB10.lean` `idRegister`: same masks and values (`debugResources = ⟨6, 4, 2⟩`, `dczid` 4, `ctr` `0x44 <<< 16`) | MATCH |
| PMU counter options `[6, 31]` (X925) and `[6, 20]` (A725) | `GB10.lean` `core`: `pmuEventCounterCounts` `[6, 31]` / `[6, 20]` | MATCH |
| Errata: X925 affected by Arm 4193781 | `x925Errata`: 4193781 true | MATCH |
| X925 errata, complete list | `x925Errata` also has Arm 3324334 true | SOURCED outside Part 1: Linux `ARM64_ERRATUM_3194386` (MSR SSBS not self-synchronizing) lists "Cortex-X925 erratum 3324334" (7.0.0-1019-nvidia `arch/arm64/Kconfig` line 1139, SHA-256 `20d303a7fe9fda08ecf8e2364c5f85fb070099be2a9a6a06b2a771b15aa40164`); `cpu_errata.c` has `MIDR_ALL_VERSIONS(MIDR_CORTEX_X925)`; the boot config has `CONFIG_ARM64_ERRATUM_3194386=y` |
| A725 errata (SDEN-2832921 i12): 3114823 fixed (REVIDR[0]); 3711914 applies, workaround status unknown; no repeat-TLBI, spec-AT or BBM erratum | `GB10.lean` `a725ErratumApplies`: 3114823 false, 3711914 true; `a725ErratumClass` all false; `a725Errata` adds 3456106 true | MATCH. 3456106 is SOURCED by the same Linux entry (`Kconfig` line 1133, "Cortex-A725 erratum 3456106"; `MIDR_ALL_VERSIONS(MIDR_CORTEX_A725)`). It is in the SSBS class, which Part 1's class list does not cover |
| X925 break-before-make erratum class undecided (post-release); spec-AT residual `x925SpeculativeAt` | `GB10.lean` `x925ErratumClass`: `.breakBeforeMake` none, `.speculativeAt` none, `.repeatTlbi` true | MATCH |
| (no Part 1 row) FEAT_BBM support level | `Microarchitecture.breakBeforeMake = some .level2` on both cores | **NOT SOURCED** in retained evidence (an ID_AA64MMFR2_EL1.BBM TRM line would source it). This is the feature level, not the erratum class above. No theorem on main reads it |
| MPAM and MPAMv1p1 present; MPAMv0p1 and TME absent | as stated (X, A, dec) | MATCH |
| BRBE absent | `FEAT_BRBE` false (X, A, dec) | MATCH |
| LSE, LSE2, LRCPC, LRCPC2 present; LRCPC3 absent | as stated (X, A); LRCPC3 false (X, A) | MATCH |
| ETS present (MMFR1.ETS = 1); ETS2 excluded | `GB10.lean` `mmfr1Ets` (ETS = 1) and `withEts`: `FEAT_ETS2` false | MATCH |
| Cache: private L1 I/D and L2 per PE; one L3 per cluster (CPUs 0–9 and 10–19); 64-byte lines | `cache`: L1 I/D and L2 private per PE; L3 index 0 shared by 0–9, index 10 shared by 10–19; line size 64 everywhere | MATCH |
| Memory map: 21 early-RAM ranges | 21 `.ram` entries | MATCH (count) |
| GICD base `0x06800000` | `.mmioBase .interruptDistributor 109051904` = `0x6800000` | MATCH |
| GICR `0x06880000`–`0x06d7ffff` (5 MiB) | `⟨109576192, 5242880⟩` = `0x6880000`, length 5 MiB | MATCH |
| ITS `0x06840000`–`0x0685ffff` | `⟨109314048, 131072⟩` = `0x6840000`–`0x685ffff` | MATCH |
| Serial console base `0x16a00000` | `.mmioBase .serialConsole 379584512` = `0x16a00000` | MATCH |
| Boot-log "SSBS not fully self-synchronizing" workaround (2026-12-16) | `x925Errata` 3324334 and `a725Errata` 3456106 (the per-core IDs of Linux erratum 3194386) | MATCH |
| TLB organization (cited to FEATURE-SOURCES.md) | `x925Tlb`, `a725Tlb` | **NOT SOURCED** (see Part 3). No theorem on main reads `tlbBank` |
| VHE witness, host registers, SCR_EL3, EDSCR, MDCR_EL3, MPAM defaults, EL0 mode | not in `GB10Data` (witness-side, from the archived client tree) | not checkable on main |

## Root boot-log read, 2026-12-16 (Doug, boss D2043)

Each "CPU features: detected" line maps to a feature that is `true` in both `X` and `A`:

| Line | Feature |
| --- | --- |
| Address and generic authentication (QARMA3) | PAuth, PACQARMA3 |
| GICv3 CPU interface | GICv3 (`dec` = none) |
| HCRX_EL2 | HCX |
| VHE | VHE |
| BTI | BTI |
| ARMv8.4 TTL | TTL |
| DC clean to PoP and PoDP | DPB, DPB2 |
| CRC32 | CRC32 |
| DIT | DIT |
| E0PD | E0PD |
| ECV | ECV |
| EPAN | PAN3 |
| EVT | EVT |
| FGT | FGT |
| LDAPR | LRCPC |
| LSE | LSE |
| PAN | PAN |
| PMUv3 | PMUv3 |
| RAS and RASv1p1 | RAS, RASv1p1 |
| SB | SB |
| TLB range | TLBIRANGE |
| WFxT | WFxT |
| XNX | XNX |
| MPAM | MPAM |
| SSBS | SSBS (the line does not show SSBS2, see Part 3) |
| SVE | SVE |
| AMU on CPU0–19 | AMUv1 |
| Hardware dirty bit on CPU0–19 | HAFDBS |

Today's SSBS, DIT and RAS detections all MATCH. Other notes on the read:

- "Broken broadcast TLBI completion" is the repeat-TLBI workaround, which agrees with X925
  4193781.
- "SSBS not fully self-synchronizing" is the Linux erratum 3194386 workaround. Its per-core IDs
  are the data's X925 3324334 and A725 3456106 rows.
- The read shows no MTE line. The Linux MTE capability requires MTE2, so this agrees with
  `FEAT_MTE2` false but says nothing about `FEAT_MTE`.
- Erratum-workaround lines ("Broken broadcast TLBI completion", "SSBS not fully self-synchronizing")
  fire if **any** CPU is affected. They do not show that every CPU is affected.
- The CNTPOFF line has no separate feature row on main.

---

# Part 3: FEATURE-SOURCES

These are the sources for each feature value in `GB10Data` that the retained evidence supports.
The original per-feature table (`FEATURE-SOURCES.md` in the R3 packet) was never committed.
Features not listed here (most of the 216 `X` rows) have **no retained source**. Their values
come from the generator input `ArmCertV1.Machine.GB10`, whose olean SHA-256 is in Part 1
("Generated data provenance").

| Feature (value) | Source |
| --- | --- |
| PARange = 2, 40-bit PA | X925 TRM 102807_0001_05 lines 24629–24631; A725 TRM 107652_0001_04 lines 25073–25075 |
| RME (false) | ID_AA64PFR0_EL1.RME[55:52] = 0: X925 TRM 22951–22953; A725 TRM 23538–23540 |
| SME, SME2 and SME_* (false) | ID_AA64PFR1_EL1.SME[27:24] = 0: X925 TRM 23163–23165; A725 TRM 23721–23723 |
| CSSC (false) | ID_AA64ISAR2_EL1.CSSC = 0: X925 TRM 24395–24398; A725 TRM Table A-277 (RES0 for [63:28]) |
| GCS (false) | X925 PFR1 GCS[47:44] = 0, TRM 23140–23142; A725 PFR1 RES0 slice [63:36], Table A-261 line 23711; Linux HWCAP_GCS clear and PR_GET_SHADOW_STACK_STATUS returns EINVAL (2026-12-04) |
| SVE (true), max VL 128 | maxSVE ratification record 20261116T1805Z; boot-log SVE line (2026-12-16) |
| LSE (true) | X925 feature table 1474; A725 1328; ISAR0.Atomic = 2 (X925 24040, A725 24538); boot-log line |
| LSE2 (true) | X925 feature table 1548; A725 1416 |
| LRCPC, LRCPC2 (true); LRCPC3 (false) | X925 feature table 1578–1579; A725 1436–1437; ISAR1.LRCPC = 2 (X925 24251, A725 24737); boot-log LDAPR line |
| ETS (true), ETS2 (false) | MMFR1.ETS = 1 (X925 24754, A725 25207); on main via `GB10.lean` `mmfr1Ets` and `withEts` |
| MPAM, MPAMv1p1 (true); MPAMv0p1 (false) | source-backed core table (R3, not retained); boot-log MPAM lines |
| TME (false) | source-backed core table (R3, not retained) |
| BRBE, BRBEv1p1 (false) | both core profiles (R3, not retained). Linux 7.0.0-1019 offers no branch records on either core type: `armv8_pmuv3_0` and `armv8_pmuv3_1` have no `caps/branches`, and `arm_brbe.c` lines 475–489 read ID_AA64DFR0_EL1 on a core of each type. Not a direct reading of the field |
| SSBS, DIT, RAS, RASv1p1 (true) | root boot log 2026-12-16 |
| SSBS2 (true) | Arm's manuals for both cores at revision r0p1 (Cortex-X925 TRM 102807_0001_05, Table A-293; Cortex-A725 TRM 107652_0001_04, Table A-261): ID_AA64PFR1_EL1.SSBS is 0b0010. On 2026-12-27 a program could read and write SSBS with MRS and MSR on core 10 (Cortex-A725) and core 15 (Cortex-X925). The field itself was not read on this machine: the boot log shows only that it is 1 or more, and Linux hides it from EL0 on these cores (erratum 3194386) |
| BTI, TTL, DPB, DPB2, CRC32, E0PD, ECV, PAN, PAN3, EVT, FGT, PMUv3, SB, TLBIRANGE, WFxT, XNX (true) | root boot log 2026-12-16. These are system-scope capabilities: Linux reports the sanitised minimum over all CPUs, so each holds on every CPU |
| GICv3, VHE, HCX (true) | root boot log 2026-12-16. Linux decides these on the boot CPU (`ARM64_CPUCAP_STRICT_BOOT_CPU_FEATURE`) and compares every other CPU with it when that CPU starts; a difference stops the kernel. The kernel runs with all 20 CPUs, so each holds on every CPU |
| PAuth, PACQARMA3 (true) | root boot log 2026-12-16. Linux decides address authentication on the boot CPU (`ARM64_CPUCAP_BOOT_CPU_FEATURE`); a CPU with another level is not brought up. All 20 CPUs are up, so it holds on every CPU. Generic authentication is a system-scope capability |
| AMUv1, HAFDBS (true) | root boot log 2026-12-16. These are weak-local capabilities: their lines name a CPU list, and `on CPU0-19` is what makes them hold on all 20 CPUs |
| MTE (true) | The two tables named at SSBS2 above: ID_AA64PFR1_EL1.MTE is 0b0001 when the core's input BROADCASTMTE is low and 0b0011 when it is high. FEAT_MTE is true for both |
| MTE2 (false) | The manuals do not decide this: it needs the value 0b0001. Linux 7.0.0-1019 compares MTE2 on every CPU with the boot CPU when it starts, and a difference stops the kernel (`cpufeature.c` lines 2924–2930, 3627–3678). So all 20 CPUs have it or none. The ID register that Linux shows to programs has the minimum over all CPUs, and there MTE = 1 (2026-12-27). So no CPU has MTE2 |
| Errata X925 4193781 | pinned Linux `arm64_repeat_tlbi_list` and `ARM64_ERRATUM_4118414` (Part 1); boot-log TLBI line |
| Errata X925 3324334, A725 3456106 (SSBS) | Linux `ARM64_ERRATUM_3194386`: 7.0.0-1019-nvidia `Kconfig` lines 1133 and 1139; `cpu_errata.c` `erratum_spec_ssbs_list`; boot-log workaround line 2026-12-16. This is Linux's applicability table, not a retained Arm SDEN |
| TLB organization, FEAT_BBM level 2 | **no retained source**. No theorem on main reads either value; Doug decides whether to un-decide them or attest them from the TRM |

---

# Part 4: four differences between model v10 and GB10, and how model v11 answers

Arm leaves some choices to the maker of a core. Model v10 answers each of them with one fixed value. The numbers below
are lines of `model/sources/inputs/sail-inputs/31-armcert-c47-impdef.sail` before our patches. Patches 013 to 015 change
what the model does in these four cases.

On 2026-12-27 small programs without special rights ran under Linux 7.0.0-1019-nvidia on core 10 (Cortex-A725 r0p1) and
core 15 (Cortex-X925 r0p1). Floating-point exceptions were measured again on core 0 (Cortex-A725) and core 8
(Cortex-X925), with one operation for each of the six kinds and its trap enable bit written as 1. No operation gave a
signal, and each one set its flag in FPSR. `DC CVAU` was measured again on core 0 (Cortex-A725) and core 17
(Cortex-X925). They show what a program sees, with the kernel's part in it. The programs and their output are not in
this repository. Not every other answer was tested. There GB10 can behave differently from the model.

| Choice | Model v10 | GB10, as measured | Model v11 |
| --- | --- | --- | --- |
| `IC IVAU` by a program on a page that it may execute but not read (234) | no fault | the program gets SIGSEGV (`SEGV_ACCERR`) on both core types | fault. **Model v10 did not allow this fault** |
| Traps for floating-point exceptions (184, 186) | a program can switch them on | on both core types the bits 0x9f00 of FPCR read back as 0, and 0/0 gives no signal | the bits read as 0, and no exception traps |
| Bits LEN and STRIDE of FPCR (174) | read back as written | Cortex-A725: read back as written. Cortex-X925: read as 0 | as written or 0, chosen anew at each read, because Linux can move a program between the two core types |
| `DC CVAU` by a program on an address without a page, on a page without any rights and on a page that it may only execute (744) | fault | no signal on both core types | no fault |

When a program wrote LEN and STRIDE on a Cortex-A725, moved to a Cortex-X925 and came back, both fields read as 0.

The answer for `DC CVAU` counts only if the field LoUU of CLIDR_EL1 is 0. For the Cortex-X925 Arm's manual gives this
value. For the Cortex-A725 we have no manual that gives LoUU. We conclude that it is 0: `DC CVAU` raises no fault there
on an address without a page, and Arm allows that only if LoUU and LoUIS are 0 (DDI 0487 M.c, D7.5.9).
