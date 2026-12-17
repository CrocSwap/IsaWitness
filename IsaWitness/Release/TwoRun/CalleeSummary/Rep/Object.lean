/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Base
/-!
# `CalleeSummary.Rep.Object`: values, roots, credits, scalar-constructor cells

Ported from lean-runtime `Representation/{Value,Object,Credits}` (D2309).
-/
@[expose] public section

namespace IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export
set_option autoImplicit true
universe u




/-! Logical values and reference roots for the first sequential heap relation.
A scalar is an immediate odd word. Heap references name logical cells; their
physical pointer is established by the heap realization, not guessed from RC. -/

abbrev ObjectId := Nat

namespace Scalar

/-- Lean's boxed-in-pointer scalar payload is the upper 63 bits. -/
def encode (value : BitVec 63) : BitVec 64 := BitVec.append value 1#1

def decode (word : BitVec 64) : Option (BitVec 63) :=
  if word.getLsbD 0 then some (BitVec.extractLsb' 1 63 word) else none


theorem tagged (value : BitVec 63) : (encode value).getLsbD 0 = true := by
  unfold encode
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  rfl

theorem roundtrip (value : BitVec 63) : decode (encode value) = some value := by
  unfold decode
  rw [tagged value]
  simp only [ite_true, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', encode, BitVec.append_eq, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and]
  have : ¬ (1 + i < 1) := by omega
  simp only [this, ite_false, show 1 + i - 1 = i by omega]

theorem nonzero (value : BitVec 63) : encode value ≠ 0#64 := by
  intro h
  have := tagged value
  rw [h] at this
  simp at this

end Scalar

inductive Value where
  | scalar (value : BitVec 63)
  | object (id : ObjectId)
  deriving DecidableEq, BEq, Repr

/-- Owned references contribute to RC. Borrows do not; raw storage and disposal
rights are separate phases and cannot be treated as ordinary Lean values. -/
inductive RootMode where
  | owned | borrowed | storage | disposal
  deriving DecidableEq, BEq, Repr

inductive Location where
  | register (index : Fin 31)
  | slot (address : BitVec 64)
  deriving DecidableEq, BEq, Repr

namespace Location

def read (location : Location) (state : Mach) : BitVec 64 :=
  match location with
  | .register index => state.gpr.get index
  | .slot address => readLE state.mem address 8

def Admitted (permissions : Permissions) : Location → Prop
  | .register _ => True
  | .slot address => address.toNat + 8 ≤ 2^64 ∧
      ∀ offset, offset < 8 → permissions.readable (address + BitVec.ofNat 64 offset)

end Location

structure Root where
  id : Nat
  location : Location
  value : Value
  mode : RootMode
  deriving DecidableEq, BEq, Repr

/-- Ghost credits are counted from distinct physical root locations. A later
route theorem must transport or consume these roots; RC bits alone do not
manufacture ownership or uniqueness. -/
def credits (roots : List Root) (mode : RootMode) (id : ObjectId) : Nat :=
  (roots.filter (fun root => decide (root.mode = mode ∧ root.value = .object id))).length


theorem credits_cons (root : Root) (roots : List Root) (mode : RootMode) (id : ObjectId) :
    credits (root :: roots) mode id =
      (if root.mode = mode ∧ root.value = .object id then 1 else 0) + credits roots mode id := by
  simp [credits, List.filter_cons]
  split <;> simp_all [Nat.add_comm]






/-- Consumer-owned scalar constructor representation. The payload predicate
sees only bytes inside this object's payload, and must identify one logical
value. There are no managed child fields: m_other is required to be zero.
Arithmetic validity/canonicality of the logical value is a separate predicate. -/
structure ScalarCtor (α : Type u) where
  request : AllocRequest
  tag : BitVec 8
  ctorTag : tag.toNat ≤ 243
  payload : (Fin (request.layout.bytes - 8) → BitVec 8) → α → Prop
  functional : ∀ bytes first second, payload bytes first → payload bytes second → first = second

/-- Raw/initializing storage and disposal are not live Lean values. Persistence is also a
separate phase: the same RC0 bits cannot turn raw storage into a persistent
source value without its representation and ownership transition. RC1 under
construction retains a unique storage ticket until payload commit. -/
inductive Phase (α : Type u) where
  | raw
  | initializing
  | live (value : α)
  | persistent (value : α)
  | disposing (value : α)

structure Cell (α : Type u) where
  id : ObjectId
  page : Option Nat
  base : BitVec 64
  spec : ScalarCtor α
  phase : Phase α

namespace Cell

def object (cell : Cell α) : LiveObject := ⟨cell.base, cell.spec.request⟩

def payloadBytes (cell : Cell α) (state : Mach) :
    Fin (cell.spec.request.layout.bytes - 8) → BitVec 8 :=
  fun offset => state.mem (cell.base + BitVec.ofNat 64 (8 + offset.val))

def PayloadRelated (cell : Cell α) (state : Mach) : Prop :=
  match cell.phase with
  | .raw | .initializing => True
  | .live value | .persistent value | .disposing value =>
      cell.spec.payload (cell.payloadBytes state) value

def ModeAllowed (cell : Cell α) (mode : RootMode) : Prop :=
  match cell.phase with
  | .raw | .initializing => mode = .storage
  | .live _ | .persistent _ => mode = .owned ∨ mode = .borrowed
  | .disposing _ => mode = .disposal

def CountsRelated (cell : Cell α) (roots : List Root) (state : Mach) : Prop :=
  let rc := (Header.read cell.base state).rc
  match cell.phase with
  | .raw =>
      rc = 0#32 ∧ credits roots .storage cell.id = 1 ∧
      credits roots .owned cell.id = 0 ∧ credits roots .borrowed cell.id = 0 ∧
      credits roots .disposal cell.id = 0
  | .initializing =>
      rc = 1#32 ∧ credits roots .storage cell.id = 1 ∧
      credits roots .owned cell.id = 0 ∧ credits roots .borrowed cell.id = 0 ∧
      credits roots .disposal cell.id = 0
  | .live _ =>
      rc.toNat = credits roots .owned cell.id ∧
      0 < credits roots .owned cell.id ∧ credits roots .owned cell.id < 2^31 ∧
      credits roots .storage cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .persistent _ =>
      rc = 0#32 ∧ credits roots .storage cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .disposing _ =>
      rc = 1#32 ∧ credits roots .disposal cell.id = 1 ∧
      credits roots .owned cell.id = 0 ∧ credits roots .borrowed cell.id = 0 ∧
      credits roots .storage cell.id = 0

/-- Concrete bytes and logical ownership agree for one supported object.
Negative/shared/sticky RC and managed child graphs are outside this first
pilot relation; admitting them requires their own preserving producers. -/
structure Related (cell : Cell α) (roots : List Root) (state : Mach) : Prop where
  wellFormed : cell.object.WellFormed
  nonScalar : cell.base.getLsbD 0 = false
  size : (Header.read cell.base state).size = BitVec.ofNat 16 cell.spec.request.layout.bytes
  other : (Header.read cell.base state).other = 0#8
  tag : (Header.read cell.base state).tag =
    match cell.phase with | .raw => 0#8 | _ => cell.spec.tag
  payload : cell.PayloadRelated state
  counts : cell.CountsRelated roots state

/-- Destructive source updates need a single owned reference AND no live
borrow. Merely observing RC1 does not produce this capability. -/
def Exclusive (cell : Cell α) (roots : List Root) : Prop :=
  (∃ value, cell.phase = .live value) ∧
  credits roots .owned cell.id = 1 ∧ credits roots .borrowed cell.id = 0


theorem exclusive_rc_one (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (exclusive : cell.Exclusive roots) :
    (Header.read cell.base state).rc = 1#32 := by
  rcases exclusive with ⟨⟨value, phase⟩, owned, _⟩
  have count := related.counts
  simp only [CountsRelated, phase] at count
  apply BitVec.eq_of_toNat_eq
  simpa [owned] using count.1


theorem live_rc_one_unique (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (value : α) (phase : cell.phase = .live value)
    (rc : (Header.read cell.base state).rc = 1#32)
    (noBorrows : credits roots .borrowed cell.id = 0) : cell.Exclusive roots := by
  have count := related.counts
  simp only [CountsRelated, phase] at count
  refine ⟨⟨value, phase⟩, ?_, noBorrows⟩
  simpa [rc] using count.1.symm

end Cell

/-- A root's concrete word is checked against the same logical heap. -/
def RootRelated (cells : List (Cell α)) (root : Root) (state : Mach) : Prop :=
  match root.value with
  | .scalar value =>
      root.location.read state = Scalar.encode value ∧
      (root.mode = .owned ∨ root.mode = .borrowed)
  | .object id => ∃ cell, cell ∈ cells ∧ cell.id = id ∧
      root.location.read state = cell.base ∧ cell.ModeAllowed root.mode






theorem credits_owned_cons (root : Root) (roots : List Root) (target id : ObjectId)
    (owned : root.mode = .owned) (value : root.value = .object target) (mode : RootMode) :
    credits (root :: roots) mode id = credits roots mode id +
      (if mode = .owned ∧ id = target then 1 else 0) := by
  rw [credits_cons, owned, value]
  by_cases same : id = target
  · subst id
    cases mode <;> simp [Nat.add_comm]
  · have different : target ≠ id := Ne.symm same
    cases mode <;> simp [same, different]

/-- Uniqueness of logical keys gives equality of represented cells without
requiring decidable equality of consumer payload predicates. -/
theorem eq_of_nodup_keys {β γ : Type _} (key : β → γ) (items : List β)
    (unique : (items.map key).Nodup) (first second : β)
    (hf : first ∈ items) (hs : second ∈ items) (same : key first = key second) :
    first = second := by
  induction items with
  | nil => simp at hf
  | cons head tail ih =>
      have nodup := List.nodup_cons.mp unique
      simp only [List.mem_cons] at hf hs
      rcases hf with rfl | hf <;> rcases hs with rfl | hs
      · rfl
      · exact False.elim (nodup.1 (List.mem_map.mpr ⟨second, hs, same.symm⟩))
      · exact False.elim (nodup.1 (List.mem_map.mpr ⟨first, hf, same⟩))
      · exact ih nodup.2 hf hs


end IsaWitness.Release.TwoRun.CalleeSummary.Rep
