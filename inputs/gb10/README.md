# GB10 chip-fact generator seeds (boss D441, 2026-12-12)

Source and evidence for `IsaWitness/Chip/GB10/Data.lean`. Nothing here is a Lean build target: the Chip package
globs only `IsaWitness.Chip.*` (srcDir `../..`), so `packages/Chip/gen/**` is never compiled by `lake build`.

## Files
| path | what | sha256 | origin (GB10) |
|---|---|---|---|
| `GenGB10Data.lean` | generator as run 2026-12-04 (non-module) | 46c4e7fe | `burn-3-scratch/layer-composition-inventory-20261204/pinned/chip-36d8a46b/gen/` = `repos/.ct1-module-step-f/generator-replay/GenGB10DataOriginal.lean` |
| `GenGB10Data.module.lean` | module-system port (2026-12-05); its replay failed: `cannot import non-module Gb10LinuxDeploymentV2` (`replay-20261205/generator-replay.log`) | 8a601943 | `repos/.ct1-module-step-f/generator-replay/GenGB10Data.lean` |
| `inputs/ArmCertV1/Machine/GB10.lean` | `ArmCertV1.Machine.GB10` | e87cb8df | `sprint/pipeline-c1-r2-04e/foundation/` (tracked, clean, in rebuild-foundation commit a0782998; the farm's GB10.olean symlink pointed at this checkout's build) |
| `inputs/ArmCertV1/Machine/Profile.lean` | its import `ArmCertV1.Machine.Profile` | b3fbcc2a | same checkout |
| `inputs/Gb10LinuxDeploymentV2.lean` | `Gb10LinuxDeploymentV2` | a1d6dd18 | `burn-5-scratch/t0-prefault-r4f-n2/`; its PREFAULT-R4F-N2-SHA256SUMS pairs this source with olean 41d5a2f7 = the receipt's olean |
| `inputs/FamilyStaticInputs.lean` | `FamilyStaticInputs` (majority version, 8 identical copies incl. pipeline-seeds package releases) | a751205c | `pipeline-seeds/.../package-releases/package-a-3f20fa759e80/` |
| `inputs/FamilyStaticInputs.first-slice-variant.lean.txt` | the other version found (3 copies); differs only in 5 Linux source-citation rows (`rseq_entry.h` line ranges, one `jump_label.h` row) | bfd47bcd | `pipeline-seeds/.../package-releases/f1-first-slice/` |
| `inputs/R4fAdmissionChecks.lean` | `R4fAdmissionChecks` | dee8ca5f | `burn-6-scratch/b-peer-root-20261202/r4f-c/src/`; its `ol/` olean = receipt's 60401661 |
| `capture/id-registers.tsv` | raw per-PE ID-register capture (PE, encoding, value or SIGILL) | 421e38e0 | `repos/.ct1-module-step-f/` |
| `capture/id-registers-{candidate,generated}.txt` | derived tables (identical) | 5d244918 | same |
| `capture/probe_gb10_id_registers.c` | capture program source (the binary's DWARF names this file; one version exists, also in CertiFFI pre-D191 history) | 51d34e17 | `sprint/launch-1/user-passage/*/contract-os/evidence/` |
| `capture/probe-gb10-idregs.binary.sha256` | sha256 of the capture binary (not committed) | | `repos/.ct1-module-step-f/probe-gb10-idregs` |
| `receipt-20261204/` | original receipt (`RECEIPT.md`: input olean sha256s), `SHA256SUMS`, compile script, generator log, raw generator output | | `chip-36d8a46b/` |
| `replay-20261205/` | 2026-12-05 replay logs (original generator: all checks true, wrote Data.lean; module port: failed) | | `repos/.ct1-module-step-f/generator-replay/` |

Source-to-olean correspondence: only Gb10LinuxDeploymentV2 and R4fAdmissionChecks are paired with the receipt's
olean sha256 by a checksum file. GB10/Profile are the sources of the checkout that built the farm olean (olean now
deleted). For FamilyStaticInputs the receipt's olean (f5adcf42) and its build dir
(`burn-2-scratch/family-first-slice-20261201/execution-spine-gate-wip`) no longer exist, so which of the two versions
built it is not proven; the 5 differing rows are Linux citations that the generator does not read.

## Regeneration
The generator `#eval`s the four input modules (which import ArmFull and the 2026-12 ArmCert closure:
T0SyscallDeployment, FamilyStaticProfile, BNamedGB10Peer, GB10RawIdRegs, ArmCert.Profile.*) and writes `Data.lean`
in the current directory. Command used 2026-12-04 (`receipt-20261204/lc.sh.txt`), on the canonical r4f-c farm:

    T=~/.elan/toolchains/leanprover--lean4---v4.35.0
    LEAN_PATH=<farm>:$T/lib/lean nice -n 19 $T/bin/lean -j1 -M12288 GenGB10Data.lean
    # farm = ~/fleet/sprint/pipeline-t1-pinned-source-aa1a/.pipeline-audit/fesquare-canonical-r4fc-aa1a.TlQgbJ/farm

Then apply the module-system header cut (the only difference between the raw output and the committed file):

    { head -3 Data.lean; printf 'module\npublic import IsaWitness.Chip\n\n@[expose] public section\n'; tail -n +5 Data.lean; } \
      | cmp - ../../../../IsaWitness/Chip/GB10/Data.lean

Status 2026-12-12: the raw output `receipt-20261204/Data.raw-output.lean.txt` + the header cut reproduces
`IsaWitness/Chip/GB10/Data.lean` byte for byte (checked). Re-running the generator itself is NOT currently possible:
the farm is a symlink tree whose targets are largely gone (13,703 of 68,883 links dangling, including
`ArmCertV1/Machine/GB10.olean` and `FamilyStaticInputs.olean`). Re-running needs the closure rebuilt from source
against the 2026-12 model, or the generator ported to the current IsaWitness API.
