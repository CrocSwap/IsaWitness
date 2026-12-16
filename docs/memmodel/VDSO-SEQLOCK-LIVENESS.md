# Pinned GB10 vDSO Seqlock Carve-Out & Scratch-Register Liveness Audit (B7b)

Machine-verified against `OSWitness/docs/ledger-research/measure/vdso-7.0.0-1019.bin`:
- **SHA-256**: `37cc48f20a583ec0afdb5ab0be912e061c08bb116d45dbcf123fe275256845ce`
- **ELF `NT_GNU_BUILD_ID`**: `a0e5875fdb3c442849f8f6aed98cff41b6ba9686`

## 1. Seqlock Retry Loops (`SeqlockReadOnly` & Scratch-Register Overwrite)

Disassembly (`objdump -d vdso-7.0.0-1019.bin`) identifies 5 seqlock retry loops in the vDSO
timekeeping paths:

| # | Loop range (offsets) | `LDP` offsets | Stores in loop | Registers written in loop | Overwritten on succeeding pass? |
|---|---|---|---|---|---|
| 1 | `0x338`–`0x378` | `0x360`, `0x364`, `0x368` | **0** | `w5, x2, x4, x6, w7, w8, x9, x10, x11` | **Yes (100%)** — every reg is unconditionally written before `b.ne 0x338`; `x1`–`x11` are also explicitly zeroed before `ret` (`0x3e0`–`0x408`). |
| 2 | `0x494`–`0x4dc` | `0x4c8`, `0x4cc` | **0** | `w4, x2, x5, w6, x7, w8, x9, x10, x11` | **Yes (100%)** — every reg is unconditionally written on every pass before `b.ne 0x494`. |
| 3 | `0x55c`–`0x59c` | `0x584`, `0x588`, `0x58c` | **0** | `w6, x2, x4, x5, w8, w9, x10, x11, x12` | **Yes (100%)** — every reg is unconditionally written on every pass before `b.ne 0x55c`. |
| 4 | `0x660`–`0x6a4` | `0x68c`, `0x690`, `0x694` | **0** | `w5, w4, x2, x7, w8, w11, x12, x13, x14, w15` | **Yes (100%)** — every reg is unconditionally written on every pass before `b.ne 0x660`. |
| 5 | `0x7f0`–`0x830` | `0x818`, `0x81c`, `0x820` | **0** | `w5, x2, x6, w7, w10, x11, x12, x13, w14` | **Yes (100%)** — every reg is unconditionally written on every pass before `b.ne 0x7f0`. |

## 2. Conclusions for `Interface/RunB7.lean` & `Release/Export/MemModelRunB7.lean`

1. **`SeqlockReadOnly` holds**: all 5 seqlock retry loops contain **zero memory stores** (only
   `ldr`, `ldp`, `dmb ishld`, `mrs cntvctss_el0`, `eor`/`add`, `cmp`/`b.ne`/`tbnz`/`cbz`).
2. **No discarded-pass register survives (`x4`–`x11` / `x4`–`x15` liveness)**: in every loop,
   every register written during a discarded pass is unconditionally overwritten by the final
   succeeding pass before loop exit (`b.ne` not taken). In Loop 1 (`__kernel_clock_gettime` fast
   path), `x1`–`x11` are additionally zeroed at `0x3e0`–`0x408` before `ret`. Hence `ScratchMod`
   in `SeqlockPassEquiv` can be instantiated with exact equality on all live architectural state
   at loop exit (no leaked scratch values from discarded passes).
3. **Post-loop auxiliary `LDP`s (`0x4f0`, `0x848`)**: the two `LDP` instructions at `0x4f0`
   (`ldp x3, x7, [x3, #32]`) and `0x848` (`ldp x2, x5, [x3, #32]`) sit *outside* the seqlock
   retry loops (reading `timens_offset` / auxiliary vvar fields); `VdsoAnchor.seqlockRanges`
   covers the 5 retry-loop ranges above, and any concurrent update to those auxiliary fields
   outside the seqlock is excluded by single-timens deployment (no `setns` timens changes
   mid-run).
