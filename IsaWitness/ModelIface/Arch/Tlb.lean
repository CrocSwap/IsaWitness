module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# IsaWitness.Std.Tlb (L1 hand-down, ct-1 os-tlb-r1)

Architectural TLB vocabulary and the HARDWARE-side TLB assumptions. Moved here, as a new copy with
no
OS content, from l6-2's r5v-wip `TlbContract.lean` (the OS-side `KernelTlbProtocol` /
`PermissionLagAllowed`
move to `CertiFFI.Contract.OS.Tlb`; `TlbHistoryMatchesView`, which ranges over a recorded
`PhysicalExecution`,
is retired from the claim closure under the no-recordings rule).

Arm ARM content only:
* the lookup tag, walk record with per-level read times, TLBI event, AF/DBM update, history `H`;
* `InvalidationModel` (cover relation and completion rule as a PARAMETER; errata = another model);
* `TableDiscipline` (break-before-make, consistent contiguous runs, context sync after TTBR/ASID
change);
* `Provenance`, `ArchTlbBounded` (ASSUMED hardware property, shaped for a future constrained TLB
model),
  `ArchDataCoherent` (ASSUMED data-cache coherence for Normal WB inner-shareable memory).

`AccessClass` is defined here because the source took it from the recording-bound
`FamilyExecutionView`; the L1
lead may replace it with the Std one (a rename only).

Imports nothing: no Sail state is needed for this vocabulary.
-/

namespace IsaWitness.Std.Tlb

set_option autoImplicit false

omit hMF in
/-- EL0 access class. -/
inductive AccessClass where
  | load | store | fetch
  deriving DecidableEq

omit hMF in
/-- Global history timestamp (monotone across all PEs). -/
abbrev TlbTime := Nat

omit hMF in
/-- Physical PE identifier on the global history. -/
abbrev PeId := Nat

omit hMF in
/-- AArch64 stage-1 translation table level (0..3). -/
abbrev TlbLevel := Fin 4

omit hMF in
/-- Hardware TLB lookup tag: translation regime, ASID, optional VMID (none for EL2&0 under VHE), and
  `nG`. -/
structure TlbTag where
  regime : BitVec 2
  asid : BitVec 16
  vmid : Option (BitVec 16)
  nG : Bool
  deriving DecidableEq

omit hMF in
/-- Tag match at use time: regime and VMID must match; ASID must match when `nG = true`. -/
def TlbTag.matches (entryTag useCtx : TlbTag) : Prop :=
  entryTag.regime = useCtx.regime ∧
  entryTag.vmid = useCtx.vmid ∧
  (entryTag.nG = true → entryTag.asid = useCtx.asid)

omit hMF in
/-- EL0 access permissions carried by a translation entry. -/
structure TlbPerms where
  readable : Bool
  writable : Bool
  executable : Bool
  deriving DecidableEq

omit hMF in
def TlbPerms.permits (p : TlbPerms) : AccessClass → Bool
  | .load => p.readable
  | .store => p.writable
  | .fetch => p.executable

omit hMF in
/-- Memory attributes carried by a translation entry. -/
structure TlbAttrs where
  normalWB : Bool
  innerShareable : Bool
  deriving DecidableEq

omit hMF in
/-- One level read of a translation walk (per-level read time `readTime`). -/
structure LevelRead where
  level : TlbLevel
  readTime : TlbTime
  descPA : Nat
  valid : Bool
  isLeaf : Bool
  af : Bool
  dbm : Bool
  ap2 : Bool
  nextOrOutputPA : Nat

omit hMF in
/-- A translation record used by hardware, with per-level read times `t_1 ≤ ... ≤ t_L`, allowing
stale
upper-level walk-cache entries combined with a fresh leaf. -/
structure TlbWalkRecord where
  levels : List LevelRead
  rootTTBR : BitVec 64
  tag : TlbTag
  spanBase : BitVec 64
  spanSize : Nat
  outputBase : Nat
  perms : TlbPerms
  attrs : TlbAttrs

omit hMF in
/-- Whether `va` lies anywhere in `r`'s block or contiguous span. -/
def TlbWalkRecord.vaInSpan (r : TlbWalkRecord) (va : BitVec 64) : Prop :=
  0 < r.spanSize ∧
  r.spanBase.toNat ≤ va.toNat ∧
  va.toNat < r.spanBase.toNat + r.spanSize

omit hMF in
/-- Output physical address computed by offset within `r`'s span. -/
def TlbWalkRecord.paFor (r : TlbWalkRecord) (va : BitVec 64) : Nat :=
  r.outputBase + (va.toNat - r.spanBase.toNat)

omit hMF in
/-- Non-decreasing per-level read times `t_1 ≤ ... ≤ t_L ≤ bound`. -/
def readTimesOrdered (levels : List LevelRead) (bound : TlbTime) : Prop :=
  match levels with
  | [] => False
  | [lr] => lr.readTime ≤ bound
  | lr1 :: lr2 :: rest => lr1.readTime ≤ lr2.readTime ∧ readTimesOrdered (lr2 :: rest) bound

omit hMF in
/-- First (root) level read time `t_1`. -/
def TlbWalkRecord.rootTime? (r : TlbWalkRecord) : Option TlbTime :=
  r.levels.head?.map LevelRead.readTime

omit hMF in
/-- Last (leaf) level read. -/
def TlbWalkRecord.leafRead? (r : TlbWalkRecord) : Option LevelRead :=
  r.levels.getLast?

omit hMF in
/-- A global-history TLBI event issued by `issuer`: shareability, last-level-only, TTL hint, ASID /
VMID / VA
scope, issue time, and the optional time of the issuer's completing DSB. -/
structure TlbiEvent where
  issuer : PeId
  innerShareable : Bool
  lastLevelOnly : Bool
  ttl : Option TlbLevel
  asid : Option (BitVec 16)
  vmid : Option (BitVec 16)
  vaStart : Option (BitVec 64)
  vaLen : Nat
  issueTime : TlbTime
  dsbCompleteTime : Option TlbTime

omit hMF in
/-- A hardware descriptor update (AF / DBM). -/
structure HwDescUpdate where
  time : TlbTime
  descPA : Nat
  atomicRMW : Bool
  setsAfOnlyOrClearsAp2 : Bool

omit hMF in
/-- Hardware descriptor updates are atomic RMWs that only set AF or clear AP[2] (the DBM dirty
  transition). -/
def HwDescUpdate.isAtomicAfOrDbmOnly (u : HwDescUpdate) : Prop :=
  u.atomicRMW = true ∧ u.setsAfOnlyOrClearsAp2 = true

omit hMF in
/-- Architected current mapping of `(tag, va)` at global time `t`. -/
structure CurrentMapEntry where
  pa : Nat
  perms : TlbPerms
  attrs : TlbAttrs

omit hMF in
/-- Global multi-PE history `H` for TLB and data-cache coherence. It is an abstract object here; it
is tied to an
EXECUTION by whoever instantiates it (L6), never to a recording. -/
structure TlbHistory where
  tableByteAt : TlbTime → Nat → Option (BitVec 8)
  dataByteAt : TlbTime → Nat → Option (BitVec 8)
  /-- `ttbr` was written and context-synchronized for `tag` at `t` (covers speculative walks). -/
  ttbrActiveAt : TlbTime → TlbTag → BitVec 64 → Prop
  peContextAt : TlbTime → PeId → TlbTag → Prop
  tlbiEvents : List TlbiEvent
  hwDescUpdates : List HwDescUpdate
  currentMapping : TlbTime → TlbTag → BitVec 64 → Option CurrentMapEntry
  /-- Translation record used by an EL0 access (`none` = the access faulted). -/
  usedTranslation : TlbTime → PeId → AccessClass → BitVec 64 → Option TlbWalkRecord → Prop
  usedTranslation_total : ∀ n p kind va, ∃ opt, usedTranslation n p kind va opt
  observedByte : TlbTime → PeId → AccessClass → BitVec 64 → Option (BitVec 8)

omit hMF in
/-- Invalidation semantics as a PARAMETER: `covers ev r lvl` and `completedBetween H targetPe ev t
n`
(issue-vs-completion boundary inside the model; errata = another model). -/
structure InvalidationModel where
  covers : TlbiEvent → TlbWalkRecord → TlbLevel → Prop
  completedBetween : TlbHistory → PeId → TlbiEvent → TlbTime → TlbTime → Prop

omit hMF in
/-- A covering invalidation for `(r, lvl)` completed for `targetPe` between `t_i` and `n`. -/
def InvalidationModel.hasCompletedCovering (Inv : InvalidationModel) (H : TlbHistory)
    (targetPe : PeId) (r : TlbWalkRecord) (lvl : TlbLevel) (t_i n : TlbTime) : Prop :=
  ∃ ev ∈ H.tlbiEvents, Inv.covers ev r lvl ∧ Inv.completedBetween H targetPe ev t_i n

omit hMF in
/-- Page-table discipline the Arm ARM requires for any TLB provenance guarantee. `TlbAttrs` excludes
permission and
AF/DBM bits, so permission/AF/DBM-only updates do not trigger BBM. -/
structure TableDiscipline (Inv : InvalidationModel) (H : TlbHistory) : Prop where
  breakBeforeMake :
    ∀ t1 t2 tag va e1 e2, t1 < t2 →
      H.currentMapping t1 tag va = some e1 →
      H.currentMapping t2 tag va = some e2 →
      (e1.pa ≠ e2.pa ∨ e1.attrs ≠ e2.attrs) →
      ∃ tBrk, t1 < tBrk ∧ tBrk < t2 ∧
        (H.currentMapping tBrk tag va = none ∨ ∀ ttbr, ¬ H.ttbrActiveAt tBrk tag ttbr) ∧
        ∀ (p : PeId) (r : TlbWalkRecord) (leaf : LevelRead),
          H.peContextAt t2 p tag →
          r.vaInSpan va → r.tag.matches tag →
          r.leafRead? = some leaf → leaf.readTime ≤ tBrk →
          Inv.hasCompletedCovering H p r leaf.level tBrk t2
  consistentContiguous :
    ∀ n p kind va r leaf,
      H.usedTranslation n p kind va (some r) →
      r.leafRead? = some leaf →
      r.vaInSpan va →
      4096 < r.spanSize →
      ∀ va2, r.vaInSpan va2 →
        ∃ e, H.currentMapping leaf.readTime r.tag va2 = some e ∧ e.pa = r.paFor va2
  contextSyncAfterTtbrAsid :
    ∀ n p useCtx, H.peContextAt n p useCtx → ∃ ttbr, H.ttbrActiveAt n useCtx ttbr

omit hMF in
/-- Provenance of a hardware-used translation record `r` for an EL0 access at `va` on PE `p` at time
  `n`. -/
def Provenance (Inv : InvalidationModel) (H : TlbHistory)
    (n : TlbTime) (p : PeId) (va : BitVec 64) (r : TlbWalkRecord) : Prop :=
  readTimesOrdered r.levels n ∧
  (∀ lr ∈ r.levels, lr.valid = true) ∧
  (∃ leaf, r.leafRead? = some leaf ∧ leaf.isLeaf = true ∧ leaf.af = true) ∧
  (∃ t1, r.rootTime? = some t1 ∧ H.ttbrActiveAt t1 r.tag r.rootTTBR) ∧
  (∃ useCtx, H.peContextAt n p useCtx ∧ r.tag.matches useCtx) ∧
  r.vaInSpan va ∧
  (∀ lr ∈ r.levels, ¬ Inv.hasCompletedCovering H p r lr.level lr.readTime n)

omit hMF in
/-- **Hardware TLB assumption (ASSUMED; a constrained TLB model proves it later with no signature
  change).** -/
def ArchTlbBounded (Inv : InvalidationModel) (H : TlbHistory) : Prop :=
  TableDiscipline Inv H →
  (∀ u ∈ H.hwDescUpdates, u.isAtomicAfOrDbmOnly) ∧
  ∀ (n : TlbTime) (p : PeId) (kind : AccessClass) (va : BitVec 64) (r : TlbWalkRecord),
    H.usedTranslation n p kind va (some r) →
    Provenance Inv H n p va r ∧ r.perms.permits kind = true

omit hMF in
/-- **Data-cache coherence (ASSUMED, separate hardware piece).** -/
def ArchDataCoherent (H : TlbHistory) : Prop :=
  (∀ (n : TlbTime) (p : PeId) (kind : AccessClass) (va : BitVec 64) (r : TlbWalkRecord),
    H.usedTranslation n p kind va (some r) →
    r.attrs.normalWB = true → r.attrs.innerShareable = true →
    H.observedByte n p kind va = H.dataByteAt n (r.paFor va)) ∧
  (∀ (n : TlbTime) (p : PeId) (kind : AccessClass) (va : BitVec 64),
    H.usedTranslation n p kind va none →
    H.observedByte n p kind va = none)

end IsaWitness.Std.Tlb
