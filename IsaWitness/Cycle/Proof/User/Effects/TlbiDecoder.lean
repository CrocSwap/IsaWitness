/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.TlbiBarriers

@[expose] public section
namespace IsaWitness.Std.Tlb
set_option autoImplicit false

def tlbiOp1 (w : BitVec 32) : Nat := (w.toNat >>> 16) % 8

def tlbiCRm (w : BitVec 32) : Nat := (w.toNat >>> 8) % 16

def tlbiOp2 (w : BitVec 32) : Nat := (w.toNat >>> 5) % 8

def tlbiRt (w : BitVec 32) : Nat := w.toNat % 32

/-- Bits `[lo + len - 1 : lo]` of `x`. -/
def bitsOf (x : BitVec 64) (lo len : Nat) : Nat := (x.toNat >>> lo) % 2 ^ len

/-- VA from a TLBI operand: VA[55:12] = Xt[43:0], sign-extended from bit 55. -/
def tlbiVA (xt : BitVec 64) : BitVec 64 :=
  let a := bitsOf xt 0 44 * 4096
  BitVec.ofNat 64 (if 2 ^ 55 ≤ a then a + (2 ^ 64 - 2 ^ 56) else a)

/-- Range-operand base: BaseADDR = Xt[36:0], VA = BaseADDR << 12 (4 KiB granule). -/
def tlbiRangeVA (xt : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (bitsOf xt 0 37 * 4096)

/-- Range-operand length in bytes: (NUM + 1) << (5·SCALE + 1) pages. -/
def tlbiRangeLen (xt : BitVec 64) : Nat :=
  (bitsOf xt 39 5 + 1) * 2 ^ (5 * bitsOf xt 44 2 + 1) * 4096

/-- TTL hint of a VA op: Xt[47:44] = TG (2 bits, 0b01 = 4 KiB) : level. TG = 0b00 is no hint. Any
other TG,
and the reserved 4 KiB level 0, decode as level 0: no 4 KiB leaf lives there, so the op covers no
leaf
(an under-approximation). -/
def tlbiVaTTL (xt : BitVec 64) : Option TlbLevel :=
  let f := bitsOf xt 44 4
  if f / 4 = 0 then none else if f / 4 = 1 then some ⟨f % 4, by omega⟩ else some 0

/-- TTL hint of a range op: Xt[38:37]; 0 = no hint, else the level. -/
def tlbiRangeTTL (xt : BitVec 64) : Option TlbLevel :=
  let f := bitsOf xt 37 2
  if f = 0 then none else some ⟨f % 4, by omega⟩

/-- Decode an EL1-op TLBI (`op1 = 0`) and its operand into a global-history event.
CRm 3 / 2 = inner-shareable (VA, range); CRm 7 / 6 = the same ops LOCAL (non-shareable: they
complete only for the
issuer's own TLB under `armArchInv`). Anything else (OS-shareable, EL2 / EL3 ops such as KVM's
stage-2
`vmalls12e1is`) decodes as an event that COVERS NOTHING (`vaStart = some 0`, `vaLen = 0`): an under-
approximation. -/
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
  let vaOp (va : BitVec 64) (len : Nat) (ttl : Option TlbLevel) (last withAsid : Bool) :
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

end IsaWitness.Std.Tlb
