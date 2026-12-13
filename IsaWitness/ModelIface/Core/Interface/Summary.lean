module
public import IsaWitness.ModelIface.Core.Interface.Vocab
@[expose] public section
/-!
# IsaWitness.ModelIface.Core.Interface.Summary ([F], D542/D578)

The function-summary vocabulary of the model interface: location bits and masks, `FnSummary`, the
unary frame predicate `Respects`, the relational predicate `RespectsRel`, and the law statements the
generated layer (G) and the private proofs (P) rely on.

Rule C7: this module contains definitions and `Prop`-valued law *statements* only. Each `…Law` below
is a `def … : Prop`; its proof lives in P and reaches consumers through the single export
`IsaWitness.ModelIface.Export`.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std
namespace IsaWitness.ModelIface
set_option autoImplicit false

/-- The model state. -/
abbrev St := State

/-! ## Location bits and masks -/

/-- The bit of a location. Overlapping locations share a bit (`vlow i` and `z i`); otherwise
distinct locations get distinct bits (`BitOverlapsLaw`). Generated with the model from the `Loc`
enumeration; never from source positions. -/
def _root_.IsaWitness.Std.Loc.bit : Loc → Nat
  | .gpr i => i.val
  | .nzcv => 31
  | .pstate f => 32 + f.ctorIdx
  | .z i => 96 + i.val
  | .vlow i => 96 + i.val
  | .p i => 128 + i.val
  | .field f => 144 + f.ctorIdx
  | .bBitVec_32 k => 4096 + k.ctorIdx
  | .bVector_BitVec_32_16 k => 8192 + k.ctorIdx
  | .bVector_BitVec_32_4 k => 12288 + k.ctorIdx
  | .bVector_BitVec_64_32 k => 16384 + k.ctorIdx
  | .bBitVec_64 k => 20480 + k.ctorIdx
  | .bVector_BitVec_64_16 k => 24576 + k.ctorIdx
  | .bVector_BitVec_64_4 k => 28672 + k.ctorIdx
  | .bVector_BitVec_32_31 k => 32768 + k.ctorIdx
  | .bBool k => 36864 + k.ctorIdx
  | .bInt k => 40960 + k.ctorIdx
  | .bBitVec_1 k => 45056 + k.ctorIdx
  | .bBitVec_56 k => 49152 + k.ctorIdx
  | .bBitVec_16 k => 53248 + k.ctorIdx
  | .bBitVec_4 k => 57344 + k.ctorIdx
  | .bBitVec_128 k => 61440 + k.ctorIdx
  | .bVector_Bool_32 k => 65536 + k.ctorIdx
  | .bVector_BitVec_64_64 k => 69632 + k.ctorIdx
  | .bOption_InterruptID k => 73728 + k.ctorIdx
  | .bBitVec_8 k => 77824 + k.ctorIdx
  | .bBitVec_2 k => 81920 + k.ctorIdx
  | .bVector_BitVec_64_7 k => 86016 + k.ctorIdx
  | .bSignal k => 90112 + k.ctorIdx

/-- The mask of a list of locations. -/
def maskOf (ls : List Loc) : Nat := ls.foldr (fun l m => m ||| (1 <<< l.bit)) 0

/-- `l` overlaps no location of `mask`. -/
def OutsideMask (mask : Nat) (l : Loc) : Prop := (1 <<< l.bit) &&& mask = 0

/-- `r` and `r'` agree on every location of `mask`. -/
def AgreeOn (mask : Nat) (r r' : Regs) : Prop := ∀ l : Loc, ¬ OutsideMask mask l → Agree [l] r r'

/-! ## The summary record -/

/-- An over-approximate effect summary of one model function.
* `writes`/`wmask`: the register-write footprint and its mask (`WF`: `wmask = maskOf writes`).
* `reads`/`rmask`: the register-read footprint and its mask (`WF`: `rmask = maskOf reads`).
* `elChange`: if `false`, `PSTATE.EL` is unchanged on every result.
* `raises`: the kinds of architectural exception the function may end in.
* `calls`: the memory and exception call kinds; with no memory-write kind, `mem` and `tags` are
unchanged.
* `mayFail`: if `false`, no result is a model-internal error.
* `choice`: if `false`, `choiceState` is unchanged on every result (today's `CsKeep`; only the
  unlabelled `PreSail.choose` changes it, D582). -/
structure FnSummary where
  writes : List Loc
  wmask : Nat
  reads : List Loc
  rmask : Nat
  elChange : Bool
  raises : List RaiseKind
  calls : List CallKind
  mayFail : Bool
  choice : Bool

/-- The masks match the lists. G-data proves this once per function. -/
def FnSummary.WF (σ : FnSummary) : Prop := σ.wmask = maskOf σ.writes ∧ σ.rmask = maskOf σ.reads

/-- The call kinds that may change `mem` or `tags`. -/
def memWriteKinds : List CallKind :=
  [.write, .writeP, .writePO, .atomic, .atomicRCW, .tagWrite, .store64B, .store64BRet, .gcsPush]

/-- Summary order, checked by mask arithmetic plus small enum lists. -/
def FnSummary.LeB (σ τ : FnSummary) : Bool :=
  (σ.wmask &&& τ.wmask == σ.wmask) && (σ.rmask &&& τ.rmask == σ.rmask) &&
  (!σ.elChange || τ.elChange) && σ.raises.all (fun k => τ.raises.contains k) &&
  σ.calls.all (fun c => τ.calls.contains c) && (!σ.mayFail || τ.mayFail) &&
  (!σ.choice || τ.choice)

/-! ## Unary frame: `Respects` -/

/-- One result `r` of a run from `s` stays within `σ`. -/
def RespectsResult {α : Type} (σ : FnSummary) (s : St)
    (r : EStateM.Result (Sail.Error exception) St α) : Prop :=
  (∀ l, OutsideMask σ.wmask l → Agree [l] s.regs (resultState r).regs) ∧
  (σ.elChange = false → (resultState r).regs.PSTATE.EL = s.regs.PSTATE.EL) ∧
  (∀ (e : exception) (s' : St), r = .error (.User e) s' → RaiseKind.of e ∈ σ.raises) ∧
  (σ.mayFail = false → ∀ (e : Sail.Error exception) (s' : St), r = .error e s' → ∃ u, e = .User u) ∧
  ((∀ k ∈ memWriteKinds, k ∉ σ.calls) → (resultState r).mem = s.mem ∧
      (resultState r).tags = s.tags) ∧
  (σ.choice = false → (resultState r).choiceState = s.choiceState)

/-- The model function `m` stays within `σ` from every state. -/
def Respects {α : Type} (σ : FnSummary) (m : SailM α) : Prop := ∀ s : St, RespectsResult σ s (m s)

/-! ## Relational: `RespectsRel` -/

/-- All non-register state fields are equal (today's `SameNonRegs`). -/
def SameNonRegs (s t : St) : Prop := { s with regs := t.regs } = t

/-- Two results are related on the agreement mask `A`: the same outcome constructor, the same value
or error, agreement on `A`, and equal non-register state. -/
def RelResult {α : Type} (A : Nat) :
    EStateM.Result (Sail.Error exception) St α → EStateM.Result (Sail.Error exception) St α → Prop
  | .ok a t, .ok b t' => a = b ∧ AgreeOn A t.regs t'.regs ∧ SameNonRegs t t'
  | .error e t, .error e' t' => e = e' ∧ AgreeOn A t.regs t'.regs ∧ SameNonRegs t t'
  | _, _ => False

/-- For every agreement mask `A` that contains `σ.rmask`: runs from two states that agree on `A` and
on all non-register state give related results on `A` (today's closed-scope Agreement, generic in
the scope). A mask is closed under bit sharing by construction, so `A` needs no closure side
condition. -/
def RespectsRel {α : Type} (σ : FnSummary) (m : SailM α) : Prop :=
  ∀ A : Nat, σ.rmask &&& A = σ.rmask →
    ∀ s s' : St, AgreeOn A s.regs s'.regs → SameNonRegs s s' → RelResult A (m s) (m s')

/-- A location list is closed under bit sharing: every location sharing a bit with a member is
listed. This is the side condition of the Agreement bridge (one mask check per scope). -/
def BitClosed (V : List Loc) : Prop := ∀ l ∈ V, ∀ l' : Loc, l'.bit = l.bit → l' ∈ V

/-! ## Path specs -/

/-- A path spec: from every state meeting the guard, the run's result meets `post`. Behaviour
statements (for example "at EL0 with FEAT_IDST this handler takes a SystemRegisterTrap") use this
shape. G emits the guard and the post as literals and proves the spec by a recorded script, never a
search. -/
def Spec {α : Type} (m : SailM α) (guard : St → Prop)
    (post : St → EStateM.Result (Sail.Error exception) St α → Prop) : Prop :=
  ∀ s : St, guard s → post s (m s)

end IsaWitness.ModelIface
