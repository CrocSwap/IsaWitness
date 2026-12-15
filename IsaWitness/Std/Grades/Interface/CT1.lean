/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0
public import IsaWitness.Std.Grades.Interface.Config

/-!
# CT1 Data-Independent Timing Interface (D1640, Approved Ladder + G5, [F])

Follows `security-grades-approved.md`:
- CT0Full + `cfg.dit = true` (FEAT_DIT);
- inside the DIT window (`inWindow k`): `PSTATE.DIT = 1` (`ditActive`) and
  instruction word is DIT-listed or public control (`ditOrPubCtrl`);
- on every step: no SVE/SME (`noSveSme`);
- outside the DIT window (`¬ inWindow k`, G5): no secret-dependent operand
  (`noSecretOperandOutside`);
- P3 (Arm's DIT timing contract) is a named `CLAIM_CONDITION` in the ledger,
  never a Lean hypothesis.
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- **CT1 (Data-Independent Timing, Approved Ladder + G5)**. -/
def CT1 (cfg : GradeConfig) (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv halted : State → Prop)
    (inWindow : Nat → Prop) (ditActive : State → Prop)
    (fetchedAt : State → BitVec 32 → Prop)
    (ditOrPubCtrl noSveSme : BitVec 32 → Prop)
    (noSecretOperandOutside : State → BitVec 32 → Prop) : Prop :=
  cfg.dit = true ∧
  CT0Full step pub pubMem inv halted ∧
  ∀ (n k : Nat) (s s_k t : State) (obs obs_k : TraceObs) (w : BitVec 32),
    inv s → RunToHalt step halted n s t obs →
    k < n → RunN step k s s_k obs_k →
    fetchedAt s_k w →
    noSveSme w ∧
    (inWindow k → ditActive s_k ∧ ditOrPubCtrl w) ∧
    (¬ inWindow k → noSecretOperandOutside s_k w)


/-! ## HIGH-A / HIGH-B / MED-3 Fix Addition: Pinned `CT1Spec`

`CT1` above is DEPRECATED (free predicates & `CT0Full`). `CT1Spec` below fixes
every architectural predicate as a concrete `def`:
* `GradeConfig.Admissible cfg` and `cfg.dit = true` (MED-3);
* `CT0Return step pub pubMem inv retPC` (HIGH-A, stops at return);
* `ditActiveConcrete`: concrete `s.regs.PSTATE.DIT = 1#1` (HIGH-B);
* `lookupWord`: deterministic word lookup in pinned code image `img`;
* `isSveSmeWord`, `isFpSimdWord`, `isDitWord`: pinned AArch64 encoding
  classifiers (no caller-chosen `Prop`s);
* Window `win : PCWindow` is a public PC range `[lo, hi)`.
-/

/-- Public PC range `[lo, hi)` bounding the DIT-protected secret window. -/
abbrev PCWindow := BitVec 64 × BitVec 64

/-- Concrete window membership predicate on public PC. -/
def inPCWindow (win : PCWindow) (s : State) : Prop :=
  win.1.toNat ≤ s.regs._PC.toNat ∧ s.regs._PC.toNat < win.2.toNat

/-- Concrete architectural `PSTATE.DIT = 1` check. -/
def ditActiveConcrete (s : State) : Prop :=
  s.regs.PSTATE.DIT = 1#1

/-- Deterministic lookup of the 32-bit instruction word at `pc` in a pinned
    code image `img`. -/
def lookupWord : List (BitVec 64 × BitVec 32) → BitVec 64 → Option (BitVec 32)
  | [], _ => none
  | (a, w) :: rest, pc => if a == pc then some w else lookupWord rest pc

/-- Pinned AArch64 encoding classifier for SVE/SME instructions:
    SVE occupies `op0 = 0b0010` (`bits[28:25] == 0x2`); SME `SMSTART`/`SMSTOP`
    sit in `MSR SVCR` (`0xd503407f` mask `0xfffff0ff`). -/
def isSveSmeWord (w : BitVec 32) : Bool :=
  (((w >>> 25) &&& 0xf#32) == 0x2#32) ||
  ((w &&& 0xfffff0ff#32) == 0xd503407f#32)

/-- Pinned AArch64 encoding classifier for FP / AdvSIMD instructions:
    Data Processing SIMD/FP (`bits[28:25] ∈ {0x7, 0xf}`) and FP/SIMD loads &
    stores (`bits[27:25] ∈ {0x4, 0x6}` with `bit[26] = 1`). -/
def isFpSimdWord (w : BitVec 32) : Bool :=
  let op0 := (w >>> 25) &&& 0xf#32
  (op0 == 0x7#32) || (op0 == 0xf#32) ||
  (((w >>> 26) &&& 0x1#32) == 0x1#32 &&
   (((w >>> 25) &&& 0x7#32) == 0x4#32 || ((w >>> 25) &&& 0x7#32) == 0x6#32))

/-- Pinned AArch64 DIT-WORDS classifier: returns `true` for Armv8.4-DIT listed
    fixed-latency instructions (Data Processing Immediate `op0 ∈ {0x8, 0x9}`,
    Data Processing Register `op0 ∈ {0x5, 0xd}` excluding variable-latency
    `UDIV`/`SDIV` `0x1ac00800` mask `0x7fe0fc00`, Loads/Stores, Branches,
    `RET`, `SB`, `MSR DIT`) and `false` for SVE/SME and `UDIV`/`SDIV`. -/
def isDitWord (w : BitVec 32) : Bool :=
  if isSveSmeWord w then false
  else
    let isDiv := (w &&& 0x7fe0fc00#32) == 0x1ac00800#32
    if isDiv then false
    else
      let op0 := (w >>> 25) &&& 0xf#32
      (op0 == 0x8#32) || (op0 == 0x9#32) ||
      (op0 == 0x5#32) || (op0 == 0xd#32) ||
      (op0 == 0x4#32) || (op0 == 0x6#32) ||
      (op0 == 0xc#32) || (op0 == 0xe#32) ||
      (op0 == 0xa#32) || (op0 == 0xb#32)

/-- **Canonical CT1 (DIT-Window Constant-Time, HIGH-A/B + MED-3 closed)**:
    Only `cfg`, `img`, `win`, `step`, `pub`, `pubMem`, `inv`, and `retPC` are
    parameters; all DIT/decoder/operand checks are pinned definitions. -/
def CT1Spec
    (cfg : GradeConfig) (img : List (BitVec 64 × BitVec 32)) (win : PCWindow)
    (step : StepRel) (pub : List Loc) (pubMem : Nat → Prop)
    (inv : State → Prop) (retPC : BitVec 64) : Prop :=
  let π := SecPolicy.ofLocs pub pubMem
  GradeConfig.Admissible cfg ∧
  cfg.dit = true ∧
  CT0Return step pub pubMem inv retPC ∧
  (∀ (k : Nat) (s m : State) (obs : TraceObs),
    inv s → RunNBeforeHalt step (ReturnTo retPC) k s m obs → ¬ ReturnTo retPC m →
    ∃ w : BitVec 32,
      lookupWord img m.regs._PC = some w ∧
      isSveSmeWord w = false ∧
      (inPCWindow win m → ditActiveConcrete m ∧ isDitWord w = true) ∧
      (¬ inPCWindow win m →
        ∀ m₂ t₁ t₂ : State, inv m₂ → LowEq π m m₂ → step m t₁ → step m₂ t₂ →
          Agree pub t₁.regs t₂.regs))

end IsaWitness.Std.Grades
