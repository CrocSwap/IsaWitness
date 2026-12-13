module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Tlb

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# IsaWitness.Std.TlbiDecode (L1 hand-down, ct-1 os-tlb-r1)

The A64 `TLBI` encoding and its Xt operand, the completing barriers, and the ARCHITECTURAL
invalidation model
`armArchInv`. A verbatim copy of r5v-2b-r3 `GB10LinuxTlb` §1-§2 (ee6be0da), with `gb10ArchInv`
renamed `armArchInv`:
nothing in it is GB10- or Linux-specific. Which model a chip warrants (the errata choice, e.g.
ARM64_WORKAROUND_REPEAT_TLBI) is an L2 fact selected by the OS instance, not here.

* COVER: VMID-matching, ASID-matching (ASIDE1: non-global entries of that ASID only; VA ops: that
ASID or global;
  VMALL / VAA: all ASIDs), VA-overlapping (VA and range ops), leaf-only for last-level ops, and a
  TTL-hinted op
  covers only the level it names, on a record whose leaf is at that level.
* COMPLETE between `t` and `n` for `targetPe`: inner-shareable, or issued by `targetPe` (local op);
issued at or after
  `t`; the issuer's completing DSB at or before `n`.
* Decoding: VA ops VA = sext55(Xt[43:0] << 12), one 4 KiB page, TTL Xt[47:44]; range ops
(FEAT_TLBIRANGE) base
  Xt[36:0] << 12, length (NUM+1) << (5·SCALE+1) pages, TTL Xt[38:37]. CRm 3 / 2 inner-shareable, 7 /
  6 local.
  Anything else (OS-shareable, EL2 / EL3 ops) decodes as covering nothing: every relation
  under-approximates the
  architecture, the safe direction for the assumed hardware property `ArchTlbBounded`.

The 4 KiB granule is built into the VA / range decoding (all FEAT_TLBIRANGE uses here are TG = 4
KiB); a 16K/64K
generalisation is a separate decoder.
-/

namespace IsaWitness.Std.Tlb

set_option autoImplicit false

omit hMF in
/-- Whether a TLBI's ASID scope covers a record tag. -/
def asidCovers (ev : TlbiEvent) (tag : TlbTag) : Prop :=
  match ev.asid, ev.vaStart with
  | none, _ => True
  | some a, none => tag.nG = true ∧ tag.asid = a
  | some a, some _ => tag.nG = false ∨ tag.asid = a

omit hMF in
/-- Whether a TLBI's VA scope overlaps a record's span. -/
def vaCovers (ev : TlbiEvent) (r : TlbWalkRecord) : Prop :=
  match ev.vaStart with
  | none => True
  | some s => s.toNat < r.spanBase.toNat + r.spanSize ∧ r.spanBase.toNat < s.toNat + ev.vaLen

omit hMF in
/-- **Architectural invalidation model** (no errata). -/
def armArchInv : InvalidationModel where
  covers ev r lvl :=
    ev.vmid = r.tag.vmid ∧
    (ev.lastLevelOnly = true → ∃ leaf, r.leafRead? = some leaf ∧ leaf.level = lvl) ∧
    asidCovers ev r.tag ∧ vaCovers ev r ∧
    (∀ l, ev.ttl = some l → ∃ leaf, r.leafRead? = some leaf ∧ leaf.level = l ∧ lvl = l)
  completedBetween _ targetPe ev t n :=
    (ev.innerShareable = true ∨ ev.issuer = targetPe) ∧
    t ≤ ev.issueTime ∧ ∃ c, ev.dsbCompleteTime = some c ∧ ev.issueTime < c ∧ c ≤ n

/-! ## 2. TLBI decoding -/

omit hMF in
/-- A64 `TLBI` (SYS with L = 0, op0 = 01, CRn = 8). -/
def isTlbiWord (w : BitVec 32) : Bool := (w &&& 0xfff8f000#32) == 0xd5088000#32

omit hMF in
/-- `DSB ISH` or `DSB SY` (the full barriers that complete a broadcast TLBI). -/
def isFullDsbWord (w : BitVec 32) : Bool := w == 0xd5033b9f#32 || w == 0xd5033f9f#32

omit hMF in
/-- The barriers that complete `ev` on its issuer: `DSB ISH` / `DSB SY` for an inner-shareable op;
additionally
`DSB NSH` (0xd503379f) for a local (non-shareable) op, e.g. ASID rollover's `tlbi vmalle1; dsb nsh`.
-/
def dsbCompletes (ev : TlbiEvent) (w : BitVec 32) : Bool :=
  isFullDsbWord w || (!ev.innerShareable && w == 0xd503379f#32)

omit hMF in
def tlbiOp1 (w : BitVec 32) : Nat := (w.toNat >>> 16) % 8
omit hMF in
def tlbiCRm (w : BitVec 32) : Nat := (w.toNat >>> 8) % 16
omit hMF in
def tlbiOp2 (w : BitVec 32) : Nat := (w.toNat >>> 5) % 8
omit hMF in
def tlbiRt (w : BitVec 32) : Nat := w.toNat % 32

omit hMF in
/-- Bits `[lo + len - 1 : lo]` of `x`. -/
def bitsOf (x : BitVec 64) (lo len : Nat) : Nat := (x.toNat >>> lo) % 2 ^ len

omit hMF in
/-- VA from a TLBI operand: VA[55:12] = Xt[43:0], sign-extended from bit 55. -/
def tlbiVA (xt : BitVec 64) : BitVec 64 :=
  let a := bitsOf xt 0 44 * 4096
  BitVec.ofNat 64 (if 2 ^ 55 ≤ a then a + (2 ^ 64 - 2 ^ 56) else a)

omit hMF in
/-- Range-operand base: BaseADDR = Xt[36:0], VA = BaseADDR << 12 (4 KiB granule). -/
def tlbiRangeVA (xt : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (bitsOf xt 0 37 * 4096)

omit hMF in
/-- Range-operand length in bytes: (NUM + 1) << (5·SCALE + 1) pages. -/
def tlbiRangeLen (xt : BitVec 64) : Nat :=
  (bitsOf xt 39 5 + 1) * 2 ^ (5 * bitsOf xt 44 2 + 1) * 4096

omit hMF in
/-- TTL hint of a VA op: Xt[47:44] = TG (2 bits, 0b01 = 4 KiB) : level. TG = 0b00 is no hint. Any
other TG,
and the reserved 4 KiB level 0, decode as level 0: no 4 KiB leaf lives there, so the op covers no
leaf
(an under-approximation). -/
def tlbiVaTTL (xt : BitVec 64) : Option TlbLevel :=
  let f := bitsOf xt 44 4
  if f / 4 = 0 then none else if f / 4 = 1 then some ⟨f % 4, by omega⟩ else some 0

omit hMF in
/-- TTL hint of a range op: Xt[38:37]; 0 = no hint, else the level. -/
def tlbiRangeTTL (xt : BitVec 64) : Option TlbLevel :=
  let f := bitsOf xt 37 2
  if f = 0 then none else some ⟨f % 4, by omega⟩

omit hMF in
/-- Decode an EL1-op TLBI (`op1 = 0`) and its operand into a global-history event.
CRm 3 / 2 = inner-shareable (VA, range); CRm 7 / 6 = the same ops LOCAL (non-shareable: they
complete only for the
issuer's own TLB under `armArchInv`). Anything else (OS-shareable, EL2 / EL3 ops such as KVM's
stage-2
`vmalls12e1is`) decodes as an event that COVERS NOTHING (`vaStart = some 0`, `vaLen = 0`): an
under-approximation. -/
def decodeTlbi (w : BitVec 32) (xt : BitVec 64) (issuer : PeId) (t : TlbTime)
    (dsb : Option TlbTime) : TlbiEvent :=
  let asid : BitVec 16 := BitVec.ofNat 16 (bitsOf xt 48 16)
  let base : TlbiEvent :=
    { issuer, innerShareable := false, lastLevelOnly := false, asid := none, vmid := none,
      vaStart := none, vaLen := 0, issueTime := t, dsbCompleteTime := dsb, ttl := none }
  let nothing : TlbiEvent := { base with vaStart := some 0, vaLen := 0 }
  if tlbiOp1 w ≠ 0 then nothing else
  let crm := tlbiCRm w
  let isIS := crm == 3 || crm == 2
  let isVa := crm == 3 || crm == 7
  let isRange := crm == 2 || crm == 6
  if !(isVa || isRange) then nothing else
  let b := { base with innerShareable := isIS }
  let vaOp (va : BitVec 64) (len : Nat) (ttl : Option TlbLevel) (last : Bool) (withAsid : Bool) :
      TlbiEvent :=
    { b with lastLevelOnly := last, asid := if withAsid then some asid else none,
             vaStart := some va, vaLen := len, ttl := ttl }
  if isVa then
    match tlbiOp2 w with
    | 0 => b                                                        -- VMALLE1(IS)
    | 1 => vaOp (tlbiVA xt) 4096 (tlbiVaTTL xt) false true            -- VAE1(IS)
    | 2 => { b with asid := some asid }                              -- ASIDE1(IS)
    | 3 => vaOp (tlbiVA xt) 4096 (tlbiVaTTL xt) false false           -- VAAE1(IS)
    | 5 => vaOp (tlbiVA xt) 4096 (tlbiVaTTL xt) true true             -- VALE1(IS)
    | 7 => vaOp (tlbiVA xt) 4096 (tlbiVaTTL xt) true false            -- VAALE1(IS)
    | _ => nothing
  else
    match tlbiOp2 w with
    | 1 => vaOp (tlbiRangeVA xt) (tlbiRangeLen xt) (tlbiRangeTTL xt) false true   -- RVAE1(IS)
    | 3 => vaOp (tlbiRangeVA xt) (tlbiRangeLen xt) (tlbiRangeTTL xt) false false  -- RVAAE1(IS)
    | 5 => vaOp (tlbiRangeVA xt) (tlbiRangeLen xt) (tlbiRangeTTL xt) true true    -- RVALE1(IS)
    | 7 => vaOp (tlbiRangeVA xt) (tlbiRangeLen xt) (tlbiRangeTTL xt) true false   -- RVAALE1(IS)
    | _ => nothing


/-! ## Decoder checks -/

theorem decode_vale1is : (decodeTlbi 0xd50883bf#32 0 0 0 none).innerShareable = true ∧
    (decodeTlbi 0xd50883bf#32 0 0 0 none).lastLevelOnly = true := by decide
theorem decode_aside1is :
    (decodeTlbi 0xd5088341#32 (0x0005000000000000#64) 0 0 none).asid = some 5#16 ∧
    (decodeTlbi 0xd5088341#32 (0x0005000000000000#64) 0 0 none).vaStart = none := by decide
/-- A level-3-hinted `tlbi vale1is` (TTL = 0b0111) carries `ttl = some 3`; an unhinted one carries
  none. -/
theorem decode_ttl : (decodeTlbi 0xd50883a0#32 0x0000700000000000#64 0 0 none).ttl = some 3 ∧
    (decodeTlbi 0xd50883a0#32 0 0 0 none).ttl = none := by decide
/-- A local `tlbi vale1` (CRm = 7) is a last-level VA op that is NOT inner-shareable (issuer-only
completion);
`tlbi vmalle1` (local, ASID rollover) is the all-entries local op; `dsb nsh` completes a local op
only. -/
theorem decode_vale1_local : (decodeTlbi 0xd50887a0#32 0 0 0 none).innerShareable = false ∧
    (decodeTlbi 0xd50887a0#32 0 0 0 none).lastLevelOnly = true ∧
    (decodeTlbi 0xd508871f#32 0 0 0 none).vaStart = none ∧
    (decodeTlbi 0xd508871f#32 0 0 0 none).asid = none ∧
    dsbCompletes (decodeTlbi 0xd508871f#32 0 0 0 none) 0xd503379f#32 = true ∧
    dsbCompletes (decodeTlbi 0xd508831f#32 0 0 0 none) 0xd503379f#32 = false := by decide

/-- An EL2-op TLBI (`tlbi vmalls12e1is`, op1 = 4) covers nothing: `vaStart = some 0`, `vaLen = 0`.
  -/
theorem decode_el2op_nothing : (decodeTlbi 0xd50c87df#32 0 0 0 none).vaStart = some 0 ∧
    (decodeTlbi 0xd50c87df#32 0 0 0 none).vaLen = 0 := by decide

end IsaWitness.Std.Tlb
