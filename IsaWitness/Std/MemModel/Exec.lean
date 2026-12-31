/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Rel
public import IsaWitness.Std.MemModel.Variant
/-!
# Candidate Execution Structure for Armv8/v9 Axiomatic Memory Model (M1)

Defines event kinds, event annotations, and `CandidateExec` parameterized by an
arbitrary event carrier `E : Type` (instantiated to `Fin n` for decidable
checking in M4 and `herd7 -dumpes` validation in V1, and kept abstract for
meta-theorems T1/T2).

Event sets and primitive relations correspond directly to `aarch64.cat`,
`aarch64hwreqs.cat`, `aarch64deps.cat`, `aarch64util.cat`, `aarch64fences.cat`,
and `aarch64loc.cat` in herdtools7 7.59 (`6a13e0317d`).
-/

namespace IsaWitness.Std.MemModel

set_option autoImplicit false
@[expose] public section

/-- Thread (PE) identifier. -/
abbrev ThreadId := Nat

/-- Physical/virtual address (64-bit). -/
abbrev Addr := BitVec 64

/-- Register identifier (for `same-gpr` / `lrrs` register dependencies). -/
abbrev RegId := Nat

/-- Instruction instance identifier (for `same-instance` / `sm`). -/
abbrev InstId := Nat

/-- Barrier kinds corresponding to `aarch64fences.cat`. -/
inductive BarrierKind where
  | dmbFull
  | dmbLd
  | dmbSt
  | dsbFull
  | dsbLd
  | dsbSt
  | isb
  deriving DecidableEq, Repr

/-- Core event kinds across EL0 (plus extension points for VMSA/ifetch/MTE). -/
inductive EventKind where
  | read
  | write
  | regRead
  | regWrite
  | barrier (k : BarrierKind)
  | branch       -- `B` / `BCC` (conditional branch)
  | dcCvau       -- `DC.CVAU`
  | ic           -- `IC.IVAU` / `IC.IALLU` / `IC.IALLUIS`
  | tlbi         -- `TLBI`
  | excEntry     -- `EXC-ENTRY`
  | excRet       -- `EXC-RET`
  | fault        -- `FAULT`
  deriving DecidableEq, Repr

/-- Per-event metadata matching the event sets of `aarch64.cat`. -/
structure Event where
  kind : EventKind
  /-- `Exp` (true) vs `Imp`/`NExp` (false). -/
  isExplicit : Bool := true
  /-- Acquire (`A`: LDAR, LDAXR, LDADDAL, etc.). -/
  isAcquire : Bool := false
  /-- Acquire-PC (`Q`: LDAPR, LDAPUR). -/
  isAcquirePC : Bool := false
  /-- Release (`L`: STLR, STLXR, LDADDL, etc.). -/
  isRelease : Bool := false
  /-- Exclusive (`X`: LDXR/STXR). -/
  isExclusive : Bool := false
  /-- Atomic RMW (`AMO`: LSE LDADD/SWP/CAS). -/
  isAtomic : Bool := false
  /-- No-return atomic (`NoRet`: STADD/STSET without destination register). -/
  isNoRet : Bool := false
  /-- Tag access (`Tag` / `T`, MTE). -/
  isTag : Bool := false
  /-- Initial write (`IW`). -/
  isInit : Bool := false
  /-- SVC exception entry (`SVC`). -/
  isSvc : Bool := false
  /-- Conditional branch (`BCC`). -/
  isBcc : Bool := false
  /-- Intrinsic address-source register read (`ADDR`). -/
  isAddrSrc : Bool := false
  /-- Intrinsic data-source register read (`DATA`). -/
  isDataSrc : Bool := false
  /-- Thread identifier (`none` for initial writes `IW`). -/
  tid : Option ThreadId := none
  /-- Memory location (base address; `none` for non-memory events). -/
  loc : Option Addr := none
  /-- Access width in bytes (used for mixed-size byte overlap in M3). -/
  size : Nat := 4
  /-- General-purpose register id (for `Rreg`/`Wreg`). -/
  reg : Option RegId := none
  /-- Value read or written (64-bit). -/
  val : BitVec 64 := 0#64
  /-- Dynamic instruction instance id (`same-instance`). -/
  instId : InstId := 0
  /-- A read exempt from hazard order by SVE, SME or a vector load in streaming mode.
      HBBTV keeps order with FEAT_SME_FA64 for streaming ASIMD. We drop it there too. -/
  dropsReadHazard : Bool := false
  /-- SVE or SME read, excluding streaming Advanced SIMD.
      Treating SME loads as SVE loads is our choice and only weakens order. -/
  isScalableRead : Bool := false
  /-- Final write exempt from explicit hazard order under the B2.3.7 note. -/
  dropsWriteHazard : Bool := false
  isNTRead : Bool := false
  deriving DecidableEq, Repr

/-! ## Event predicates (`.cat` sets) -/

namespace Event

def isR (e : Event) : Bool := e.kind == .read
def isW (e : Event) : Bool := e.kind == .write
def isM (e : Event) : Bool := e.isR || e.isW
def isRreg (e : Event) : Bool := e.kind == .regRead
def isWreg (e : Event) : Bool := e.kind == .regWrite
def isB (e : Event) : Bool := e.kind == .branch
def isDmbFull (e : Event) : Bool := e.kind == .barrier .dmbFull
def isDmbLd (e : Event) : Bool := e.kind == .barrier .dmbLd
def isDmbSt (e : Event) : Bool := e.kind == .barrier .dmbSt
def isDsbFull (e : Event) : Bool := e.kind == .barrier .dsbFull
def isDsbLd (e : Event) : Bool := e.kind == .barrier .dsbLd
def isDsbSt (e : Event) : Bool := e.kind == .barrier .dsbSt
def isIsb (e : Event) : Bool := e.kind == .barrier .isb
def isDcCvau (e : Event) : Bool := e.kind == .dcCvau
def isIc (e : Event) : Bool := e.kind == .ic
def isTlbi (e : Event) : Bool := e.kind == .tlbi
def isExcEntry (e : Event) : Bool := e.kind == .excEntry
def isExcRet (e : Event) : Bool := e.kind == .excRet
def isFault (e : Event) : Bool := e.kind == .fault

/-- Same-byte-range overlap check for mixed-size accesses (`loc` overlap). -/
def overlapsLoc (e₁ e₂ : Event) : Bool :=
  match e₁.loc, e₂.loc with
  | some a₁, some a₂ =>
      let x₁ := a₁.toNat
      let x₂ := a₂.toNat
      x₁ < x₂ + e₂.size && x₂ < x₁ + e₁.size
  | _, _ => false

/-- Exact same-location check (non-mixed-size). -/
def sameExactLoc (e₁ e₂ : Event) : Bool :=
  match e₁.loc, e₂.loc with
  | some a₁, some a₂ => a₁ == a₂
  | _, _ => false

end Event

/--
A candidate execution over event carrier `E`.

Primitive relations mirror the herd7 event structure plus candidate witness
relations (`rf`, `co`):
- `po`: program order (per-thread strict total order on non-init events)
- `rf`: reads-from (`W -> R`, same location)
- `co`: coherence order (per-location strict total order on writes)
- `rmw`: read-modify-write pair (`R -> W`, both `lxsx` and `amo`)
- `amo`: atomic RMW pair (LSE single-instruction atomic)
- `lxsx`: load-exclusive / store-exclusive pair
- `sm`: same-memory / single-copy-atomic equivalence class (`sca-class`)
- `iicoData`, `iicoCtrl`, `iicoOrder`: intra-instruction causal orderings
-/
structure CandidateExec (E : Type) where
  ev : E → Event
  po : Rel E
  rf : Rel E
  co : Rel E
  rmw : Rel E
  amo : Rel E
  lxsx : Rel E
  sm : Rel E
  iicoData : Rel E
  iicoCtrl : Rel E
  iicoOrder : Rel E

namespace CandidateExec

variable {E : Type} (ex : CandidateExec E)

/-- Lift a Boolean event predicate to an `ESet E`. -/
def setOf (p : Event → Bool) : ESet E := fun e => p (ex.ev e) = true

def R : ESet E := ex.setOf Event.isR
def W : ESet E := ex.setOf Event.isW
def M : ESet E := ex.setOf Event.isM
def Exp : ESet E := ex.setOf (fun e => e.isExplicit)
def Imp : ESet E := ex.setOf (fun e => !e.isExplicit)
def A : ESet E := ex.setOf (fun e => e.isAcquire)
def Q : ESet E := ex.setOf (fun e => e.isAcquirePC)
def L : ESet E := ex.setOf (fun e => e.isRelease)
def NTRead : ESet E := ex.setOf (fun e => e.isR && e.isNTRead)
def NoRet : ESet E := ex.setOf (fun e => e.isNoRet)
def Tag : ESet E := ex.setOf (fun e => e.isTag)
def IW : ESet E := ex.setOf (fun e => e.isInit)
def Rreg : ESet E := ex.setOf Event.isRreg
def Wreg : ESet E := ex.setOf Event.isWreg
def B : ESet E := ex.setOf Event.isB
def BCC : ESet E := ex.setOf (fun e => e.isB && e.isBcc)
def ADDR : ESet E := ex.setOf (fun e => e.isAddrSrc)
def DATA : ESet E := ex.setOf (fun e => e.isDataSrc)
def DMBFull : ESet E := ex.setOf Event.isDmbFull
def DMBLd : ESet E := ex.setOf Event.isDmbLd
def DMBSt : ESet E := ex.setOf Event.isDmbSt
def DSBFull : ESet E := ex.setOf Event.isDsbFull
def DSBLd : ESet E := ex.setOf Event.isDsbLd
def DSBSt : ESet E := ex.setOf Event.isDsbSt
def ISB : ESet E := ex.setOf Event.isIsb
def DcCvau : ESet E := ex.setOf Event.isDcCvau
def Ic : ESet E := ex.setOf Event.isIc
def Tlbi : ESet E := ex.setOf Event.isTlbi
def ExcEntry : ESet E := ex.setOf Event.isExcEntry
def ExcRet : ESet E := ex.setOf Event.isExcRet
def Svc : ESet E := ex.setOf (fun e => e.isSvc)
def Fault : ESet E := ex.setOf Event.isFault

/-- Internal relation (`int`: same thread). -/
def intRel : Rel E := fun e₁ e₂ =>
  (ex.ev e₁).tid.isSome ∧ (ex.ev e₁).tid = (ex.ev e₂).tid

/-- External relation (`ext`: different threads, including `IW`). -/
def extRel : Rel E := fun e₁ e₂ => ¬ ex.intRel e₁ e₂

/-- Same-location relation (`loc`), parameterized by `Variant.mixed`. -/
def locRel (v : Variant) : Rel E := fun e₁ e₂ =>
  if v.mixed then
    Event.overlapsLoc (ex.ev e₁) (ex.ev e₂) = true
  else
    Event.sameExactLoc (ex.ev e₁) (ex.ev e₂) = true

/-- Same-GPR relation (`same-gpr`, `aarch64loc.cat:2`). -/
def sameGpr : Rel E := fun e₁ e₂ =>
  ((ex.ev e₁).isRreg || (ex.ev e₁).isWreg) = true ∧
  ((ex.ev e₂).isRreg || (ex.ev e₂).isWreg) = true ∧
  (ex.ev e₁).reg.isSome ∧ (ex.ev e₁).reg = (ex.ev e₂).reg

/-- Same dynamic instruction instance (`same-instance`). -/
def sameInstance : Rel E := fun e₁ e₂ =>
  ex.intRel e₁ e₂ ∧ (ex.ev e₁).instId = (ex.ev e₂).instId

/-- From-reads (`fr = rf^-1 ; co`, `cos.cat`). -/
def fr : Rel E := rComp (rInv ex.rf) ex.co

/-- Internal from-reads (`fri = fr & int`). -/
def fri : Rel E := rInter ex.fr ex.intRel

/-- Internal coherence (`coi = co & int`). -/
def coi : Rel E := rInter ex.co ex.intRel

/-- Coherence-after (`ca = fr | co`, `cos.cat:10`). -/
def ca : Rel E := rUnion ex.fr ex.co

/-- Single-copy atomic equivalence class (`sca-class = [M & Exp]; sm; [M & Exp]`,
    `aarch64util.cat:138`). -/
def scaClass : Rel E :=
  let me := sInter ex.M ex.Exp
  rComp (rComp (rIdOn me) ex.sm) (rIdOn me)

/-- Basic structural well-formedness of a candidate execution (`rf` / `co` / `rmw`). -/
structure WellFormed (v : Variant) : Prop where
  rf_type : ∀ w r, ex.rf w r → ex.W w ∧ ex.R r ∧ ex.locRel v w r
  rf_func : ∀ w₁ w₂ r, ex.rf w₁ r → ex.rf w₂ r → w₁ = w₂
  co_loc : ∀ w₁ w₂, ex.co w₁ w₂ → ex.W w₁ ∧ ex.W w₂ ∧ ex.locRel v w₁ w₂
  co_irrefl : Irreflexive ex.co
  co_trans : Transitive ex.co
  co_total_same_loc : ∀ w₁ w₂, ex.W w₁ → ex.W w₂ → ex.locRel v w₁ w₂ → w₁ ≠ w₂ →
    ex.co w₁ w₂ ∨ ex.co w₂ w₁
  rmw_type : ∀ r w, ex.rmw r w → ex.R r ∧ ex.W w ∧ ex.po r w ∧ ex.locRel v r w

end CandidateExec

end
end IsaWitness.Std.MemModel
