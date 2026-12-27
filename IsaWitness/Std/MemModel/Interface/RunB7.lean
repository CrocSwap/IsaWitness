/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunFacts

/-!
# Thin Foundational Interface for Option B Stage 2 (B7: vvar Seqlock & Flag-Only Env Writes)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629; Rule 7).

Two refinements of Stage 1 (`Interface/Run.lean`) from hardware measurements (`GB10-C2-LEDGER` §5):
1. **D1738(a) vvar seqlock carve-out**: the pinned vDSO reads `[vvar]` time data with `LDP` inside
   seqlock read sections, so an environment write can land between an `LDP`'s two single-copy
   accesses and `BlocksAtBoundaries` is FALSE for cycles inside those sections.
   * `boundaryOrderOutside inSec R` drops ALL boundary order for cycle steps in `inSec`, while
     keeping full boundary ordering for every cycle outside `inSec` and between atomic steps.
     Because `boundaryOrderOutside` alone would allow a seqlock read to observe an env write many
     steps later, correctness for cycles inside `inSec` rests ENTIRELY on `SeqlockPassEquiv`.
   * `SeqlockReadOnly inSec R` states that carved-out seqlock cycles perform no explicit writes
     (true for vDSO `ldr`/`dmb ishld`/`ldp` sections), ensuring `obs_chain` holds verbatim for
     every cycle outside `inSec`.
   * `VdsoAnchor` anchors `inSec` to a pinned vDSO `buildId`, mapping base, and section offset
     ranges.
   * `SeqlockPassEquiv` states the named pass-level premise for intervals `[lo, hi)` of carved-out
     cycles: post-pass state modulo dead scratch registers equals a race-free sequential pass
     using ONLY the env writes inside `[lo, hi)`.
2. **Hardware AF (`TCR_EL1.HA`) flag-only env descriptor writes**: when hardware AF is enabled and
   the OS ages AF on resident pages mid-run, env-side flag-only updates to little-endian 8-byte
   descriptors (`SCTLR_EL1.EE = 0`, maintained by `SysOK`/`KernelMaintained`) are the normal case.
   * `FlagsOnlyByte off b1 b2` characterizes byte-level agreement modulo AP[2]/DBM (bit 7 = byte 0
     bit 7) and AF (bit 10 = byte 1 bit 2), matching `IsaWitness.Std.Translate.FlagsOnly`.
   * `EnvDescFlagsOnly endMem inWindow descAddrs R` is scoped to a step window `inWindow` (e.g.,
     post-seal / card window after `mlockall` + R1 knobs exclude `kcompactd`/`khugepaged`/swap-out/
     NUMA-hinting `PROT_NONE`, so `.env` descriptor writes in `inWindow` are flag-only; pre-seal
     or kernel-initiated page-table mutations are outside `inWindow` or classified `.os`).

## Ledger Instantiation Guard (reviewer-2 MED-2)
The parameters `inSec`, `inWindow`, `descAddrs`, `ScratchMod`, `actualAfter`, `seqAfter` are free
at the interface level and MUST be pinned by the deployment/ledger (leaving `ScratchMod := ⊤` or
`descAddrs := ∅` would be vacuous):
* `inSec R k` pinned to `VdsoAnchor.inSection a (cyclePC R k)` for the pinned vDSO anchor `a`
  (a broader `inSec` weakens `ConformsRunV2BOutside` and strengthens `SeqlockPassEquiv`);
* `descAddrs` pinned to the PAs of every descriptor read by the thread's walks;
* `ScratchMod` pinned to equality on all architectural state outside dead loop-scratch registers;
* `actualAfter` / `seqAfter` pinned to the real run's post-pass state vs Sail's sequential pass
  applying ONLY the env writes inside `[lo, hi)`.
-/

open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
namespace IsaWitness.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-! ## 1. D1738(a) vvar seqlock carve-out -/

/-! ## 2. Hardware AF (`TCR_EL1.HA`) flag-only env descriptor writes -/

/-- Two bytes at byte-offset `off` within an 8-byte little-endian AArch64 translation-table
descriptor (`SCTLR_EL1.EE = 0`, maintained by `SysOK`/`KernelMaintained`) agree on every bit
except AP[2]/DBM (bit 7 = byte 0 bit 7) and AF (bit 10 = byte 1 bit 2). Byte-level counterpart of
`IsaWitness.Std.Translate.FlagsOnly`. -/
def FlagsOnlyByte (off : Nat) (b1 b2 : BitVec 8) : Prop :=
  match off % 8 with
  | 0 => ∀ k : Nat, k ≠ 7 → b2.toNat.testBit k = b1.toNat.testBit k
  | 1 => ∀ k : Nat, k ≠ 2 → b2.toNat.testBit k = b1.toNat.testBit k
  | _ => b2 = b1

/-- Window-scoped flag-only env descriptor write premise: for every step `i` in `inWindow`
(pinned by the ledger to the post-seal / card window, after `mlockall` and R1 knobs exclude
`kcompactd`/`khugepaged`/swap-out/NUMA-hinting `PROT_NONE`), every atomic `.env` write in `R` to
a walked descriptor address (`descAddrs p.1`, pinned to all descriptors read by the thread's
walks) changes at most the AF (bit 10) / AP[2]-DBM (bit 7) bits relative to the pre-step memory
`memAt endMem R i`. Pre-seal or kernel-initiated page-table mutations are outside `inWindow` or
classified `.os`. -/
def EnvDescFlagsOnly (endMem : HwTrace → Addr → BitVec 8) (inWindow : Nat → Prop)
    (descAddrs : Addr → Prop) (R : HwRunTrace) : Prop :=
  ∀ (i : Nat) (ws : List (Addr × BitVec 8)),
    inWindow i → R.steps[i]? = some (.atomic .env ws) →
      ∀ p ∈ ws, descAddrs p.1 →
        FlagsOnlyByte (p.1.toNat % 8) (memAt endMem R i p.1) p.2

end
end IsaWitness.Std.MemModel.Conformance
