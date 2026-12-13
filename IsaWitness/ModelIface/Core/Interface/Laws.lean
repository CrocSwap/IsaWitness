module
public import IsaWitness.ModelIface.Core.Interface.Summary
public import ArmFull.AbstractReal
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.Laws ([F], D542/D578)

The step laws as two structures of `Prop` fields (statements only, rule C7). The proofs live in P.
G's recorded scripts index these fields the same way they index the rule table (burn-5, from 11,386
frame and 12,757 relational steps: 35 frame and 10 relational semantic rules are in use).
Definitional steps (beta, delta, match, `ev_jp`/`ev_beta`/`ev_hyp`/`ev_cases`/`ev_unfold_head`) need
no law. The ExceptT run forms, loops (`natFix`, `forIn`, `sailUntilFuelM`, `sailWhileFuelM`) and
`Eq.ndrec` are DERIVED from these fields generically, in the G kit or P, not stated here.

Laws whose statement needs a per-register fact take it as a hypothesis (`RegSetCopy`, `RegSetAgree`,
`RegKeepsEL`, `RegReads`); G-data proves those once per register (about 12 ms each, measured by
burn-5). `RegFootprint` is derived from `RegSetCopy` once in P (`SetCopyFootprintLaw`).
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
namespace IsaWitness.ModelIface
set_option autoImplicit false

/-- Writing register `r` changes only the locations of `ls`. Per-register G-data lemma. -/
def RegFootprint {α : Type} (r : RegisterRef Regs α) (ls : List Loc) : Prop :=
  ∀ (v : α) (regs : Regs) (l : Loc), OutsideMask (maskOf ls) l → Agree [l] regs (r.set v regs)

/-- Writing register `r` keeps `PSTATE.EL`. Per-register G-data lemma (false for PSTATE). -/
def RegKeepsEL {α : Type} (r : RegisterRef Regs α) : Prop :=
  ∀ (v : α) (regs : Regs), (r.set v regs).PSTATE.EL = regs.PSTATE.EL

/-- Reading register `r` depends only on the locations of `ls`. Per-register G-data lemma. -/
def RegReads {α : Type} (r : RegisterRef Regs α) (ls : List Loc) : Prop :=
  ∀ regs regs' : Regs, AgreeOn (maskOf ls) regs regs' → r.get regs = r.get regs'

/-- Writing register `r` is carried entirely by its own locations `ls`: the write equals copying
those locations from the written state. Per-register G-data lemma; the write-site goal of the
recorded scripts. -/
def RegSetCopy {α : Type} (r : RegisterRef Regs α) (ls : List Loc) : Prop :=
  ∀ (v : α) (a : Regs), r.set v a = ls.foldr (fun l acc => l.copy (r.set v a) acc) a

/-- The locations `ls` written by register `r` do not depend on the old state. Per-register G-data
lemma (as cheap as `RegSetCopy`); the hypothesis of the relational write law. -/
def RegSetAgree {α : Type} (r : RegisterRef Regs α) (ls : List Loc) : Prop :=
  ∀ (v : α) (a b : Regs), Agree ls (r.set v a) (r.set v b)

/-- The unary frame laws. -/
structure StepLaws : Prop where
  /-- Callee citation, and every widening: `Respects` is monotone in `LeB`. -/
  leB : ∀ (σ τ : FnSummary), σ.WF → τ.WF → σ.LeB τ = true →
    ∀ {α : Type} (m : SailM α), Respects σ m → Respects τ m
  bind : ∀ (σ : FnSummary) {α β : Type} (m : SailM α) (k : α → SailM β),
    Respects σ m → (∀ a, Respects σ (k a)) → Respects σ (m >>= k)
  pure : ∀ (σ : FnSummary) {α : Type} (a : α), Respects σ (pure a : SailM α)
  ite : ∀ (σ : FnSummary) {α : Type} (c : Prop) [Decidable c] (t e : SailM α),
    Respects σ t → Respects σ e → Respects σ (if c then t else e)
  dite : ∀ (σ : FnSummary) {α : Type} (c : Prop) [Decidable c] (t : c → SailM α) (e : ¬c → SailM α),
    (∀ h, Respects σ (t h)) → (∀ h, Respects σ (e h)) → Respects σ (if h : c then t h else e h)
  map : ∀ (σ : FnSummary) {α β : Type} (f : α → β) (m : SailM α),
    Respects σ m → Respects σ (f <$> m)
  readReg : ∀ (σ : FnSummary) {α : Type} (r : RegisterRef Regs α), Respects σ (readReg r)
  writeReg : ∀ (σ : FnSummary) {α : Type} (r : RegisterRef Regs α) (v : α) (ls : List Loc),
    σ.WF → RegSetCopy r ls → maskOf ls &&& σ.wmask = maskOf ls →
    (σ.elChange = false → RegKeepsEL r) → Respects σ (writeReg r v)
  throw : ∀ (σ : FnSummary) {α : Type} (e : exception),
    RaiseKind.of e ∈ σ.raises → Respects σ (sailThrow e : SailM α)
  assert : ∀ (σ : FnSummary) (p : Bool) (msg : String),
    (p = false → σ.mayFail = true) → Respects σ (assert p msg)
  /-- The generic catch (`ArmFull.sailTryCatch`, `PreSail.sailTryCatch` and the ExceptT form reduce
  to it; G derives them): the handler need only respect `σ` on the errors `p` may end in. -/
  tryCatch : ∀ (σ : FnSummary) {α : Type} (p : SailM α) (h : Sail.Error exception → SailM α),
    Respects σ p →
    (∀ e, (match e with | .User u => RaiseKind.of u ∈ σ.raises | _ => σ.mayFail = true) →
      Respects σ (h e)) →
    Respects σ (EStateM.tryCatch p h)
  occLabel : ∀ (σ : FnSummary) (n : Nat), Respects σ (occLabel n)
  /-- Any error (`ArmFull.sailThrow` unfolds to this): a User error needs its kind in `raises`, any
  other error needs `mayFail`. -/
  throwErr : ∀ (σ : FnSummary) {α : Type} (e : Sail.Error exception),
    (match e with | .User u => RaiseKind.of u ∈ σ.raises | _ => σ.mayFail = true) →
    Respects σ (EStateM.throw e : SailM α)
  logEvent : ∀ (σ : FnSummary) (e : Event), Respects σ (PreSail.logEvent e : SailM Unit)
  chooseAt : ∀ (σ : FnSummary) (q : Sail.Primitive) (l : ChoiceLabel),
    Respects σ (PreSail.chooseAt q l : SailM q.reflect)
  choose : ∀ (σ : FnSummary) (q : Sail.Primitive),
    σ.choice = true → Respects σ (PreSail.choose q : SailM q.reflect)
  pickAt : ∀ (σ : FnSummary) {α : Type} (l : ChoiceLabel) (xs : List α),
    σ.mayFail = true → Respects σ (PreSail.internal_pick_at l xs : SailM α)
  rangeAt : ∀ (σ : FnSummary) (l : ChoiceLabel) (lo hi : Int),
    σ.mayFail = true → Respects σ (PreSail.undefined_range_at l lo hi : SailM Int)
  realAt : ∀ (σ : FnSummary) {R : Type} [SailReal R] (l : ChoiceLabel),
    Respects σ (undefined_real_at (R := R) l ())
  sqrt : ∀ (σ : FnSummary) {R : Type} [SailReal R] (x : R), σ.mayFail = true → Respects σ
      (sqrt_real x)
  memRead : ∀ (σ : FnSummary) {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    σ.mayFail = true → Respects σ (PreSail.sail_mem_read req : SailM _)
  memWrite : ∀ (σ : FnSummary) {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    CallKind.write ∈ σ.calls → Respects σ (PreSail.sail_mem_write req : SailM _)
  writeByte : ∀ (σ : FnSummary) (a : Nat) (v : BitVec 8),
    CallKind.write ∈ σ.calls → Respects σ (PreSail.writeByte a v : SailM PUnit)
  writeBytes : ∀ (σ : FnSummary) {n : Nat} (a : Nat) (v : BitVec (8 * n)),
    CallKind.write ∈ σ.calls → Respects σ (PreSail.writeBytes a v : SailM Bool)

/-- The relational laws. No premise mentions the unary `Respects`: agreement on a mask that contains
every read is preserved step by step. -/
structure RelLaws : Prop where
  leB : ∀ (σ τ : FnSummary), σ.WF → τ.WF → σ.LeB τ = true →
    ∀ {α : Type} (m : SailM α), RespectsRel σ m → RespectsRel τ m
  bind : ∀ (σ : FnSummary) {α β : Type} (m : SailM α) (k : α → SailM β),
    RespectsRel σ m → (∀ a, RespectsRel σ (k a)) → RespectsRel σ (m >>= k)
  pure : ∀ (σ : FnSummary) {α : Type} (a : α), RespectsRel σ (pure a : SailM α)
  ite : ∀ (σ : FnSummary) {α : Type} (c : Prop) [Decidable c] (t e : SailM α),
    RespectsRel σ t → RespectsRel σ e → RespectsRel σ (if c then t else e)
  dite : ∀ (σ : FnSummary) {α : Type} (c : Prop) [Decidable c] (t : c → SailM α) (e : ¬c → SailM α),
    (∀ h, RespectsRel σ (t h)) → (∀ h, RespectsRel σ (e h)) → RespectsRel σ
        (if h : c then t h else e h)
  map : ∀ (σ : FnSummary) {α β : Type} (f : α → β) (m : SailM α),
    RespectsRel σ m → RespectsRel σ (f <$> m)
  readReg : ∀ (σ : FnSummary) {α : Type} (r : RegisterRef Regs α) (ls : List Loc),
    σ.WF → RegReads r ls → maskOf ls &&& σ.rmask = maskOf ls → RespectsRel σ (readReg r)
  writeReg : ∀ (σ : FnSummary) {α : Type} (r : RegisterRef Regs α) (v : α) (ls : List Loc),
    RegSetCopy r ls → RegSetAgree r ls → RespectsRel σ (writeReg r v)
  throw : ∀ (σ : FnSummary) {α : Type} (e : exception), RespectsRel σ (sailThrow e : SailM α)
  assert : ∀ (σ : FnSummary) (p : Bool) (msg : String), RespectsRel σ (assert p msg)
  tryCatch : ∀ (σ : FnSummary) {α : Type} (p : SailM α) (h : Sail.Error exception → SailM α),
    RespectsRel σ p → (∀ e, RespectsRel σ (h e)) → RespectsRel σ (EStateM.tryCatch p h)
  occLabel : ∀ (σ : FnSummary) (n : Nat), RespectsRel σ (occLabel n)
  throwErr : ∀ (σ : FnSummary) {α : Type} (e : Sail.Error exception),
    RespectsRel σ (EStateM.throw e : SailM α)
  logEvent : ∀ (σ : FnSummary) (e : Event), RespectsRel σ (PreSail.logEvent e : SailM Unit)
  chooseAt : ∀ (σ : FnSummary) (q : Sail.Primitive) (l : ChoiceLabel),
    RespectsRel σ (PreSail.chooseAt q l : SailM q.reflect)
  choose : ∀ (σ : FnSummary) (q : Sail.Primitive), RespectsRel σ
      (PreSail.choose q : SailM q.reflect)
  pickAt : ∀ (σ : FnSummary) {α : Type} (l : ChoiceLabel) (xs : List α),
    RespectsRel σ (PreSail.internal_pick_at l xs : SailM α)
  rangeAt : ∀ (σ : FnSummary) (l : ChoiceLabel) (lo hi : Int),
    RespectsRel σ (PreSail.undefined_range_at l lo hi : SailM Int)
  realAt : ∀ (σ : FnSummary) {R : Type} [SailReal R] (l : ChoiceLabel),
    RespectsRel σ (undefined_real_at (R := R) l ())
  sqrt : ∀ (σ : FnSummary) {R : Type} [SailReal R] (x : R), RespectsRel σ (sqrt_real x)
  memRead : ∀ (σ : FnSummary) {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    RespectsRel σ (PreSail.sail_mem_read req : SailM _)
  memWrite : ∀ (σ : FnSummary) {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    RespectsRel σ (PreSail.sail_mem_write req : SailM _)
  writeByte : ∀ (σ : FnSummary) (a : Nat) (v : BitVec 8),
    RespectsRel σ (PreSail.writeByte a v : SailM PUnit)
  writeBytes : ∀ (σ : FnSummary) {n : Nat} (a : Nat) (v : BitVec (8 * n)),
    RespectsRel σ (PreSail.writeBytes a v : SailM Bool)

/-- The Agreement bridge: a relational summary whose reads lie inside a bit-closed scope `V` gives
today's row form: agreement on `V` and on non-register state before implies the same outcome, with
agreement on `V` and on non-register state after. -/
def AgreementBridgeLaw : Prop :=
  ∀ (σ : FnSummary) {α : Type} (m : SailM α) (V : List Loc),
    σ.WF → RespectsRel σ m → BitClosed V → maskOf σ.reads &&& maskOf V = maskOf σ.reads →
    ∀ s s' : St, Agree V s.regs s'.regs → SameNonRegs s s' →
      match m s, m s' with
      | .ok a t, .ok b t' => a = b ∧ Agree V t.regs t'.regs ∧ SameNonRegs t t'
      | .error e t, .error e' t' => e = e' ∧ Agree V t.regs t'.regs ∧ SameNonRegs t t'
      | _, _ => False

/-- The footprint of a register write follows from its inside equation, for every register. Proved
ONCE in P by a generic copy-commutation argument over pairs of `Loc` constructors; per-register
G-data proves only the inside equation `RegSetCopy` (about 12 ms each, burn-5), never a `Loc` case
split. -/
def SetCopyFootprintLaw : Prop :=
  ∀ {α : Type} (r : RegisterRef Regs α) (ls : List Loc), RegSetCopy r ls → RegFootprint r ls

/-- Mask bits decide overlap. -/
def BitOverlapsLaw : Prop := ∀ l l' : Loc, l.overlaps l' = true ↔ l.bit = l'.bit

/-- Everything P proves about F. Part of the [X] export. -/
structure FLaws : Prop where
  bitOverlaps : BitOverlapsLaw
  setCopyFootprint : SetCopyFootprintLaw
  step : StepLaws
  rel : RelLaws
  agreementBridge : AgreementBridgeLaw

end IsaWitness.ModelIface
