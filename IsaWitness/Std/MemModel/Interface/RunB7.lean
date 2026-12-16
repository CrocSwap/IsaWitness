/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.Run

/-!
# Thin Foundational Interface for Option B Stage 2 (B7: vvar Seqlock Carve-Out & Flag-Only Env Writes)

Definitions ONLY (zero proofs, zero tactics, 100% chip-agnostic per D1629; Rule 7).

Two refinements of Stage 1 (`Interface/Run.lean`) motivated by GB10 measurements (`GB10-C2-LEDGER` §5):
1. **D1738(a) vvar seqlock carve-out**: the pinned vDSO reads `[vvar]` time data with `LDP` inside
   seqlock read sections, so an environment write can land between an `LDP`'s two single-copy
   accesses and `BlocksAtBoundaries` is FALSE for cycles inside those sections.
   * `boundaryOrderOutside inSec R` drops ordering constraints on cycle steps in `inSec`, while
     keeping full boundary ordering for every cycle outside `inSec` and between atomic steps.
   * `SeqlockReadOnly inSec R` states that carved-out seqlock cycles perform no explicit writes
     (true for vDSO `ldr`/`dmb ishld`/`ldp` sections), ensuring `obs_chain` holds verbatim for
     every cycle outside `inSec`.
   * `VdsoAnchor` anchors `inSec` to a pinned vDSO `buildId`, mapping base, and section offset
     ranges.
   * `SeqlockPassEquiv` states the named pass-level premise for intervals of carved-out cycles
     (post-pass observable state modulo dead scratch registers equals a race-free sequential pass).
2. **GB10 `TCR_EL1.HA` flag-only env descriptor writes**: Linux enables hardware AF and ages AF on
   resident pages mid-run, so env-side flag-only descriptor updates (bits 7 = AP[2]/DBM and 10 = AF
   of an 8-byte descriptor word, matching `IsaWitness.Std.Translate.FlagsOnly`) are the normal case.
   * `FlagsOnlyByte off b1 b2` characterizes byte-level agreement modulo AF (bit 10 = byte 1 bit 2)
     and AP[2]/DBM (bit 7 = byte 0 bit 7).
   * `EnvDescFlagsOnly descAddrs R` states that every atomic `env` write to a descriptor address
     modifies at most AF/DBM bits relative to the pre-step memory `memAt endMem R i`.
-/

namespace IsaWitness.Std.MemModel.Conformance

set_option autoImplicit false
@[expose] public section

/-! ## 1. D1738(a) vvar seqlock carve-out -/

/-- Does `e` belong to a user cycle step inside the carved-out seqlock section `inSec`?
Initial writes and atomic OS/environment steps are never inside a user seqlock read section. -/
def RunEv.inSeqlockCycle (inSec : Nat → Prop) {R : HwRunTrace} : RunEv R → Prop
  | .init _ => False
  | .step i _ =>
      inSec i.val ∧
        match R.steps[i] with
        | .cycle _ => True
        | .atomic _ _ => False

/-- Step-boundary order outside carved-out seqlock read sections (D1738(a), B7):
identical to `boundaryOrder R`, except neither endpoint is a user cycle in `inSec`.
Allows an environment `[vvar]` write to interleave with `LDP` halves inside a vDSO seqlock
read section without creating a `Cat.ob ∪ boundaryOrderOutside` cycle, while keeping all
boundary constraints for cycles outside `inSec` and between atomic steps. -/
def boundaryOrderOutside (inSec : Nat → Prop) (R : HwRunTrace) : Rel (RunEv R)
  | .step i1 e1, .step i2 e2 =>
      i1.val < i2.val ∧
        (RunEv.isAtomic (.step i1 e1) = true ∨ RunEv.isAtomic (.step i2 e2) = true) ∧
        ¬ RunEv.inSeqlockCycle inSec (.step i1 e1) ∧
        ¬ RunEv.inSeqlockCycle inSec (.step i2 e2)
  | _, _ => False

/-- Ordering-only boundary premise outside carved-out seqlock read sections (B7):
`Cat.ob v ex` is acyclic together with `boundaryOrderOutside inSec R`. -/
def BlocksAtBoundariesOutside (inSec : Nat → Prop) (v : Variant) (R : HwRunTrace)
    (ex : CandidateExec (RunEv R)) : Prop :=
  Irreflexive (rPlus (rUnion (Cat.ob v ex) (boundaryOrderOutside inSec R)))

/-- Every user cycle step inside `inSec` performs no explicit memory writes (true for the vDSO
seqlock read sections, which execute only `ldr`/`dmb ishld`/`ldp`). Guarantees that all writes
in `R` lie in atomic steps or cycles outside `inSec`, so `obs_chain` composes cleanly outside
`inSec`. -/
def SeqlockReadOnly (inSec : Nat → Prop) (R : HwRunTrace) : Prop :=
  ∀ (i : Fin R.steps.length) (tr : HwTrace),
    inSec i.val → R.steps[i] = .cycle tr →
      ∀ e : tr.carrier, (tr.base.ev e).tid.isSome = true → (tr.base.ev e).isW = false

/-- Multi-agent run-level C2 conformance with carved-out boundary ordering (Option B + D1738(a),
named premise): every executed run `R` has a `Cat.Consistent` multi-agent realizing execution `ex`
satisfying `BlocksAtBoundariesOutside (inSec R)`. -/
def ConformsRunV2BOutside (C : ChipMemConfig) (inSec : HwRunTrace → Nat → Prop)
    (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∃ ex : CandidateExec (RunEv R),
      RealizesRunV2 C.variant R ex ∧ Cat.Consistent C.variant ex ∧
        BlocksAtBoundariesOutside (inSec R) C.variant R ex

/-- Anchor for the carved-out vDSO seqlock read sections: pinned vDSO ELF build-id, runtime
mapping base, and inclusive byte-offset ranges of every seqlock read section in that binary. -/
structure VdsoAnchor where
  buildId : String
  vdsoBase : Nat
  seqlockRanges : List (Nat × Nat)

/-- Whether a program counter `pc` falls inside one of the anchored vDSO seqlock read sections. -/
def VdsoAnchor.inSection (a : VdsoAnchor) (pc : Nat) : Prop :=
  ∃ r ∈ a.seqlockRanges, a.vdsoBase + r.1 ≤ pc ∧ pc ≤ a.vdsoBase + r.2

/-- Named pass-level premise for D1738(a) (abstract over the architectural state `σ`):
for every contiguous seqlock pass `[lo, hi)` (where every cycle in `[lo, hi)` is in `inSec`),
the post-pass state agrees (modulo `ScratchMod`, e.g. dead scratch registers `x4`–`x11`
overwritten/dead after the retry loop) with a race-free sequential execution of the pass
starting from the pre-pass memory with the pass's atomic environment writes applied. -/
def SeqlockPassEquiv {σ : Type} (ScratchMod : σ → σ → Prop)
    (inSec : HwRunTrace → Nat → Prop)
    (actualAfter seqAfter : HwRunTrace → Nat → Nat → σ)
    (ExecutesRun : HwRunTrace → Prop) : Prop :=
  ∀ R : HwRunTrace, ExecutesRun R →
    ∀ lo hi : Nat, lo < hi → hi ≤ R.steps.length →
      (∀ k : Fin R.steps.length, lo ≤ k.val → k.val < hi →
        (∃ tr, R.steps[k] = .cycle tr) → inSec R k.val) →
      ScratchMod (actualAfter R lo hi) (seqAfter R lo hi)

/-! ## 2. GB10 `TCR_EL1.HA` flag-only env descriptor writes -/

/-- Two bytes at byte-offset `off` within an 8-byte little-endian AArch64 translation-table
descriptor agree on every bit except AP[2]/DBM (bit 7 = byte 0 bit 7) and AF (bit 10 = byte 1
bit 2). Byte-level counterpart of `IsaWitness.Std.Translate.FlagsOnly`. -/
def FlagsOnlyByte (off : Nat) (b1 b2 : BitVec 8) : Prop :=
  match off % 8 with
  | 0 => ∀ k : Nat, k ≠ 7 → b2.toNat.testBit k = b1.toNat.testBit k
  | 1 => ∀ k : Nat, k ≠ 2 → b2.toNat.testBit k = b1.toNat.testBit k
  | _ => b2 = b1

/-- Every atomic `env` write in `R` to a descriptor address `descAddrs pa` changes at most the
AF (bit 10) / AP[2]-DBM (bit 7) bits relative to the pre-step memory `memAt endMem R i`. -/
def EnvDescFlagsOnly (endMem : HwTrace → Addr → BitVec 8) (descAddrs : Addr → Prop)
    (R : HwRunTrace) : Prop :=
  ∀ (i : Nat) (ws : List (Addr × BitVec 8)),
    R.steps[i]? = some (.atomic .env ws) →
      ∀ p ∈ ws, descAddrs p.1 →
        FlagsOnlyByte (p.1.toNat % 8) (memAt endMem R i p.1) p.2

end
end IsaWitness.Std.MemModel.Conformance
