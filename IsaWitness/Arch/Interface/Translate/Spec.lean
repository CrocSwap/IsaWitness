/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-!
# EL0 stage-1 translation: functional specification (statement draft)

A pure function from a translation configuration, a physical-memory view and a virtual address to
the outcome of a
stage-1 translation of an EL0 access, with every descriptor read and the hardware flag update listed
explicitly.

Scope of this draft (v1). An EL0 access in the EL2&0 or EL1&0 regime with stage 2 off, 64-bit
descriptors
(no FEAT_D128), no FEAT_LPA2 (`DS = 0`), no permission indirection or overlays (S1PIE / S1POE), no
FEAT_HAFT, the
model's TLB disabled. Granule size, TBI, hierarchical permissions, AF / dirty-state hardware
updates, 52-bit output
addresses with the 64KB granule (FEAT_LPA), big-endian walks are all in scope. Everything listed as
out of scope is
excluded by an explicit hypothesis of the equivalence theorem (`Equiv.lean`), never silently.

Two architectural choices on this path are UNPREDICTABLE / CONSTRAINED. The spec never decides them:
it lists every
allowed result (`Result.alts`) and names the choice (`Result.residuals`):
* an instruction fetch from Device memory (`Unpredictable_INSTRDEVICE`): fault or not;
* setting the access flag when the access takes a permission or alignment fault
(`Unpredictable_AFUPDATE`), and
  setting dirty state when it takes an alignment fault (`Unpredictable_DBUPDATE`).
-/

namespace IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-- Physical memory as the walk reads it: the byte at each physical address. -/
abbrev PhysMem := Nat → BitVec 8

/-- The translation configuration of one VA half (TTBR0 or TTBR1), already decoded from the system
  registers. -/
structure Cfg where
  /-- Translation regime: `Regime_EL20` or `Regime_EL10`. -/
  regime : Regime
  /-- Granule size. -/
  tgx : TGx
  /-- `TxSZ`: the input address has `64 - txsz` bits. -/
  txsz : Nat
  /-- Top-byte-ignore for data accesses / for instruction fetches. -/
  tbi : Bool
  tbid : Bool
  /-- Walks for this half disabled (`EPDn`), and EL0 access to this half disabled (`E0PDn`). -/
  epd : Bool
  e0pd : Bool
  /-- Hierarchical permissions disabled (`HPDn`). -/
  hpd : Bool
  /-- Hardware access-flag update (`HA`) and dirty-state update (`HD`). -/
  ha : Bool
  hd : Bool
  /-- Write implies execute-never (`SCTLR.WXN`). -/
  wxn : Bool
  /-- Big-endian translation-table walks (`SCTLR.EE`). -/
  ee : Bool
  /-- Output address size in bits (`AArch64_PhysicalAddressSize` of `IPS`/`PS`). -/
  oaBits : Nat
  /-- FEAT_LPA is implemented (`Have52BitPAExt`), and the configured `PS` selects 52 bits. -/
  lpa : Bool
  ps52 : Bool
  /-- The implemented physical address size is at least 52 bits (`AArch64_PAMax () ≥ 52`). -/
  paMax52 : Bool
  /-- `MAIR` of the regime. -/
  mair : BitVec 64
  /-- `TTBRn` of the regime, for this half. -/
  ttbr : BitVec 64
  /-- Stage-1 data / instruction cacheability enabled (`SCTLR.C`, `SCTLR.I`). -/
  dcache : Bool
  icache : Bool
  /-- IMPLEMENTATION DEFINED: a misprogrammed contiguous bit (run larger than the input range)
    faults. -/
  contigFault : Bool
  /-- A block descriptor with nT (bit 16) set takes a Translation fault (FEAT_BBM level 1 or 2). -/
  nTFault : Bool

/-- An EL0 access, as translation sees it. -/
structure Access where
  fetch : Bool
  read : Bool
  write : Bool
  /-- The access is aligned to its size (for the Device-memory alignment check). -/
  aligned : Bool

/-! ## Arithmetic of the walk -/

/-- Bits of the field `[hi:lo]` of `x`, as a number. -/
def field (x : Nat) (hi lo : Nat) : Nat := (x >>> lo) % 2 ^ (hi + 1 - lo)

def granuleBits : TGx → Nat
  | .TGx_4KB => 12
  | .TGx_16KB => 14
  | .TGx_64KB => 16

def isG4 : TGx → Bool | .TGx_4KB => true | _ => false
def isG16 : TGx → Bool | .TGx_16KB => true | _ => false
def isG64 : TGx → Bool | .TGx_64KB => true | _ => false

/-- Index bits resolved per level (descriptors are 8 bytes). -/
def stride (g : TGx) : Nat := granuleBits g - 3

def Cfg.iaBits (c : Cfg) : Nat := 64 - c.txsz

/-- The level the walk starts at. -/
def Cfg.startLevel (c : Cfg) : Nat := 3 - (c.iaBits - 1 - granuleBits c.tgx) / stride c.tgx

/-- The most significant VA bit that translation looks at, plus one is the tag boundary. -/
def Cfg.addrTop (c : Cfg) (a : Access) : Nat := if c.tbid && a.fetch then 63 else
    if c.tbi then 55 else 63

/-- Bit 55 selects the VA half. -/
def upperHalf (va : BitVec 64) : Bool := va.getLsbD 55

/-- The VA is outside the half's input range: bits `[addrTop : iaBits]` are not all equal to bit 55.
  -/
def Cfg.vaOutOfRange (c : Cfg) (a : Access) (va : BitVec 64) : Bool :=
  let top := c.addrTop a
  if top < c.iaBits then false
  else
    let f := field va.toNat top c.iaBits
    if upperHalf va then f != 2 ^ (top + 1 - c.iaBits) - 1 else f != 0

/-- An output address exceeds the configured output size. -/
def Cfg.oaOutOfRange (c : Cfg) (pa : Nat) : Bool := c.oaBits < 56 && pa >>> c.oaBits != 0

/-- Base address of the start-level table, from `TTBRn`, aligned to the table size. -/
def Cfg.tableBase0 (c : Cfg) : Nat :=
  let levels := 3 - c.startLevel
  let tsize := c.iaBits - (levels * stride c.tgx + granuleBits c.tgx) + 3
  let t := c.ttbr.toNat
  if c.lpa && isG64 c.tgx && c.ps52 then
    let b := (field t 5 2 <<< 48) ||| (field t 47 6 <<< 6)
    b >>> max tsize 6 <<< max tsize 6
  else
    let b := field t 47 1 <<< 1
    b >>> tsize <<< tsize

/-- Address of the descriptor for `va` at `level` in the table at `base`. -/
def Cfg.descAddr (c : Cfg) (level : Nat) (base : Nat) (va : BitVec 64) : Nat :=
  let lsb := (3 - level) * stride c.tgx + granuleBits c.tgx
  let msb := if level == c.startLevel then c.iaBits - 1 else lsb + stride c.tgx - 1
  base ||| (field va.toNat msb lsb <<< 3)

/-- The 8-byte descriptor at `pa`, little-endian unless the walk is big-endian. -/
def readDesc (m : PhysMem) (ee : Bool) (pa : Nat) : BitVec 64 :=
  let byte (i : Nat) : Nat := (m (pa + i)).toNat
  let le : Nat := (List.range 8).foldl (fun acc i => acc ||| (byte i <<< (8 * i))) 0
  let be : Nat := (List.range 8).foldl (fun acc i => acc ||| (byte i <<< (8 * (7 - i)))) 0
  BitVec.ofNat 64 (if ee then be else le)

/-- A block (non-page leaf) descriptor is allowed at this level. -/
def Cfg.blockOK (c : Cfg) (level : Nat) : Bool :=
  match c.tgx with
  | .TGx_4KB => level == 1 || level == 2
  | .TGx_16KB => level == 2
  | .TGx_64KB => (level == 1 && c.paMax52) || level == 2

/-- Next-level table address from a table descriptor. -/
def Cfg.nextTable (c : Cfg) (d : Nat) : Nat :=
  let g := granuleBits c.tgx
  let lo := field d 47 g <<< g
  if c.lpa && isG64 c.tgx then lo ||| (field d 15 12 <<< 48) else lo

/-- Output-address base from a leaf descriptor at `level`. -/
def Cfg.leafBase (c : Cfg) (level : Nat) (d : Nat) : Nat :=
  let size := granuleBits c.tgx + stride c.tgx * (3 - level)
  let lo := field d 47 size <<< size
  if c.lpa && isG64 c.tgx then lo ||| (field d 15 12 <<< 48) else lo

/-- Size of the region a contiguous-bit run covers, in log2 entries. -/
def contiguousLog (g : TGx) (level : Nat) : Nat :=
  match g with
  | .TGx_4KB => 4
  | .TGx_16KB => if level == 2 then 5 else 7
  | .TGx_64KB => 5

/-- The contiguous bit of a leaf, where the granule and level allow one. -/
def Cfg.contiguous (c : Cfg) (level : Nat) (d : Nat) : Bool :=
  if (isG64 c.tgx && level == 1) || (isG16 c.tgx && level == 1) || (isG4 c.tgx && level == 0)
  then false else d.testBit 52

/-- The output address of `va` through a leaf at `level`: leaf base above the (possibly contiguous)
block size,
VA below it. -/
def Cfg.outputAddr (c : Cfg) (level : Nat) (base : Nat) (d : Nat) (va : BitVec 64) : Nat :=
  let tsize := granuleBits c.tgx + stride c.tgx * (3 - level)
  let msb := tsize + (if c.contiguous level d then contiguousLog c.tgx level else 0)
  ((base >>> msb) <<< msb) ||| (va.toNat % 2 ^ msb)

/-! ## Permissions (direct, EL0, no overlays) -/

/-- Hierarchical controls accumulated from table descriptors (`APTable`, `UXNTable`, `PXNTable`). -/
structure TablePerms where
  apTable : Nat := 0
  uxnTable : Bool := false
  pxnTable : Bool := false

def TablePerms.add (p : TablePerms) (d : Nat) : TablePerms :=
  { apTable := p.apTable ||| field d 62 61, uxnTable := p.uxnTable || d.testBit 60,
    pxnTable := p.pxnTable || d.testBit 59 }

/-- EL0 read / write / execute permission of a leaf `d` under table controls `t`. -/
structure Perms where
  r : Bool
  w : Bool
  x : Bool

/-- With hardware dirty-state management (`HA`, `HD`) a leaf whose DBM bit (51) is set is writable:
the model
clears AP[2] of its effective permissions (`AArch64_S1ApplyOutputPerms`). -/
def Cfg.dbmWritable (c : Cfg) (d : Nat) : Bool := c.ha && c.hd && d.testBit 51

def Cfg.el0Perms (c : Cfg) (t : TablePerms) (d : Nat) : Perms :=
  let ap := if c.dbmWritable d then field d 7 6 &&& 1 else field d 7 6
  -- AP[2:1]: 00 priv RW, 01 all RW, 10 priv RO, 11 all RO.
  let ur0 := ap == 1 || ap == 3
  let uw0 := ap == 1
  let ur := ur0 && !(t.apTable == 1 || t.apTable == 3)
  let uw := uw0 && t.apTable == 0
  let ux := !(d.testBit 54 || t.uxnTable)
  let x := if c.wxn && uw && ux then false else ux
  { r := ur, w := uw, x := x }

/-! ## Memory attributes (raw) -/

/-- The attributes of a translation, as encoded: the `MAIR` byte the leaf selects, the leaf's
shareability field,
and whether the stage-1 cacheability override applies. Decoding to the model's `MemoryAttributes` is
a separate
function of these (statement item for the next draft). -/
structure Attrs where
  mairByte : BitVec 8
  sh : Nat
  forceNC : Bool

/-- Device memory: `MAIR` attribute `0000dd00`. -/
def Attrs.device (a : Attrs) : Bool := a.mairByte.toNat >>> 4 == 0

def Cfg.attrs (c : Cfg) (acc : Access) (d : Nat) : Attrs :=
  let idx := field d 4 2
  let byte := BitVec.ofNat 8 (field c.mair.toNat (8 * idx + 7) (8 * idx))
  let dev := byte.toNat >>> 4 == 0
  -- the model replaces the attributes with Normal Non-cacheable for a fetch from Device memory or
  -- with the
  -- instruction cache off, and for a data access to Normal memory with the data cache off
  let forceNC := if acc.fetch then dev || !c.icache else !dev && !c.dcache
  { mairByte := byte, sh := field d 9 8, forceNC := forceNC }

/-! ## Outcome -/

/-- Why a translation faults. -/
inductive FaultKind
  | translation | addressSize | accessFlag | permission | alignment
  deriving DecidableEq, Repr

/-- The UNPREDICTABLE choices this path can reach. -/
inductive Residual
  /-- Instruction fetch from Device memory: the implementation may or may not take a permission
    fault. -/
  | instrDevice
  /-- Hardware AF update when the access also takes a permission or alignment fault. -/
  | afUpdateOnFault
  /-- Hardware dirty-state update when the access also takes an alignment fault. -/
  | dbUpdateOnFault
  deriving DecidableEq, Repr

/-- A hardware update of the leaf descriptor: compare-and-swap of the 8 bytes at `addr` from `old`
  to `new`. -/
structure LeafUpdate where
  addr : Nat
  old : BitVec 64
  new : BitVec 64

/-- The outcome of one translation. -/
inductive Outcome
  | ok (pa : Nat) (attrs : Attrs) (nG : Bool) (gp : Bool)
  | fault (kind : FaultKind) (level : Nat)

/-- One architecturally allowed result: an outcome and the leaf update performed with it. -/
structure Alt where
  outcome : Outcome
  update : Option LeafUpdate

/-- A translation: the descriptor addresses read in order, the leaf the walk reached (level,
descriptor address,
descriptor, table controls), and the allowed results. `alts` has exactly one element unless the
access reaches an
UNPREDICTABLE choice, listed in `residuals`; then it lists every allowed combination. -/
structure Result where
  reads : List Nat
  leaf : Option (Nat × Nat × BitVec 64 × TablePerms)
  alts : List Alt
  residuals : List Residual

/-! ## The walk -/

/-- Walk from `level` with the table at `base`, fuel bounding the levels left. Returns the
descriptor addresses
read, and either a fault with its level or the leaf (level, descriptor address, descriptor, table
controls). -/
def Cfg.walkFrom (c : Cfg) (m : PhysMem) (va : BitVec 64) :
    (fuel level base : Nat) → TablePerms → List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec
        64 × TablePerms)
  | 0, level, _, _ => ([], .error (.translation, level))
  | fuel + 1, level, base, t =>
    let a := c.descAddr level base va
    -- the model reports an out-of-range start table at level 0 and an out-of-range next table at
    -- the parent's level
    if c.oaOutOfRange a then
        ([], .error (.addressSize, if level == c.startLevel then 0 else level - 1)) else
    let d := readDesc m c.ee a
    let dn := d.toNat
    let r : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) :=
      if !dn.testBit 0 then ([], .error (.translation, level))
      else if dn.testBit 1 && level != 3 then
        let t' := if c.hpd then t else t.add dn
        c.walkFrom m va fuel (level + 1) (c.nextTable dn) t'
      else if dn.testBit 1 || c.blockOK level then
        -- leaf checks inside the walk, in the model's order
        let tsize := granuleBits c.tgx + stride c.tgx * (3 - level)
        let contigBad := c.contiguous level dn && tsize + contiguousLog c.tgx level > c.iaBits &&
            c.contigFault
        let oa := c.outputAddr level (c.leafBase level dn) dn va
        if contigBad then ([], .error (.translation, level))
        else if level < 3 && dn.testBit 16 && c.nTFault then ([], .error (.translation, level))
        else if c.oaOutOfRange oa then ([], .error (.addressSize, level))
        else if !dn.testBit 10 && !c.ha then ([], .error (.accessFlag, level))
        else ([], .ok (level, a, d, t))
      else ([], .error (.translation, level))
    (a :: r.1, r.2)

/-- The leaf update setting AF (`af`) and clearing AP[2] (`db`), if it changes the descriptor. -/
def leafUpdate (a : Nat) (d : BitVec 64) (af db : Bool) : Option LeafUpdate :=
  let n1 := if af then d ||| (1#64 <<< 10) else d
  let n2 := if db then n1 &&& ~~~(1#64 <<< 7) else n1
  if n2 != d then some { addr := a, old := d, new := n2 } else none

/-- EL0 stage-1 translation of `va`. -/
def translate (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64) : Result :=
  if c.epd || c.vaOutOfRange acc va || c.e0pd then
    { reads := [], leaf := none, alts := [{ outcome := .fault .translation 0, update := none }],
        residuals := [] }
  else
    let (reads, w) := c.walkFrom m va 4 c.startLevel c.tableBase0 {}
    match w with
    | .error (k, l) =>
        { reads := reads, leaf := none, alts := [{ outcome := .fault k l, update := none }],
                          residuals := [] }
    | .ok (level, a, d, t) =>
      let dn := d.toNat
      let attrs := c.attrs acc dn
      let p := c.el0Perms t dn
      let alignFault := !acc.fetch && attrs.device && !acc.aligned
      let permFault := if acc.fetch then !p.x else (acc.read && !p.r) || (acc.write && !p.w)
      let afWould := c.ha && !dn.testBit 10
      let dbWould := c.dbmWritable dn && acc.write
      -- a faulting access may still update AF (AFUPDATE), and on an alignment fault the dirty state
      -- (DBUPDATE)
      let faultAlts (k : FaultKind) : List Alt :=
        (if afWould then [false, true] else [false]).flatMap fun af =>
          (if k == .alignment && dbWould then [false, true] else [false]).map fun db =>
            { outcome := .fault k level, update := leafUpdate a d af db }
      let okAlt : Alt :=
        { outcome := .ok (c.outputAddr level (c.leafBase level dn) dn va) attrs (dn.testBit 11)
            (dn.testBit 50),
          update := leafUpdate a d c.ha dbWould }
      let instrDev := acc.fetch && attrs.device && p.x
      let alts : List Alt :=
        if alignFault then faultAlts .alignment
        else if instrDev then faultAlts .permission ++ [okAlt]
        else if permFault then faultAlts .permission
        else [okAlt]
      let residuals : List Residual :=
        (if instrDev then [.instrDevice] else []) ++
        (if (alignFault || permFault || instrDev) && afWould then [.afUpdateOnFault] else []) ++
        (if alignFault && dbWould then [.dbUpdateOnFault] else [])
      { reads := reads, leaf := some (level, a, d, t), alts := alts, residuals := residuals }

end IsaWitness.Std.Translate
