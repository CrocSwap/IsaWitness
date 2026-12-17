/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Rep.Heap
/-!
# `CalleeSummary.Rep.SArray`: scalar-array (ByteArray) cells and heap

Ported from lean-runtime `Representation/SArray/{Layout,Object,Heap}` (D2309).
-/
@[expose] public section

namespace IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArray
open IsaWitness.Release.Export
set_option autoImplicit true
universe u
open IsaWitness.Release.TwoRun.CalleeSummary.Rep




/-- Lean435 Linux lean_sarray_object: header8, size8, capacity8, then data. -/
def prefixBytes : Nat := 24
def alignedBytes (bytes : Nat) : Nat := 8 * ((bytes + 7) / 8)
def requestedBytes (elementSize capacity : Nat) : Nat := prefixBytes + elementSize * capacity
def alignedRequestBytes (elementSize capacity : Nat) : Nat := alignedBytes
    (requestedBytes elementSize capacity)


theorem aligned_contains (bytes : Nat) : bytes ≤ alignedBytes bytes := by
  have remainder := Nat.mod_lt (bytes + 7) (by decide : 0 < 8)
  have divided := Nat.mod_add_div (bytes + 7) 8
  unfold alignedBytes
  omega
theorem aligned_padding (bytes : Nat) : alignedBytes bytes < bytes + 8 := by
  have divided := Nat.mod_add_div (bytes + 7) 8
  unfold alignedBytes
  omega
theorem aligned_multiple (bytes : Nat) : alignedBytes bytes % 8 = 0 := by simp [alignedBytes]
theorem prefix_fits
    (elementSize capacity : Nat) : prefixBytes ≤ alignedRequestBytes elementSize capacity := by
  have contains := aligned_contains (requestedBytes elementSize capacity)
  unfold alignedRequestBytes requestedBytes at *
  omega





/-- Positive-size scalar elements, with no managed element ownership. Actual
lean_alloc_object/mi_malloc receives24+elementSize*capacity; the allocator's
usable extent may be larger. The sarray header does not store that extent. -/
structure Spec (α : Type u) where
  request : AllocRequest
  elementSize : Nat
  positive : 0 < elementSize
  elementBound : elementSize < 128
  capacity : Nat
  layout : request.layout.bytes = requestedBytes elementSize capacity
  payload : (size : Nat) → (Fin (size * elementSize) → BitVec 8) → α → Prop
  functional : ∀ size bytes first second, payload size bytes first → payload size bytes second
      → first = second

structure Cell (α : Type u) where
  id : ObjectId
  page : Option Nat
  base : BitVec 64
  spec : Spec α
  size : Nat
  linear : Bool
  phase : Rep.Phase α

namespace Cell
def object (cell : Cell α) : LiveObject := ⟨cell.base, cell.spec.request⟩
def dataAddress (cell : Cell α) (offset : Nat) : BitVec 64 := cell.base + BitVec.ofNat 64
    (prefixBytes + offset)
def dataBytes (cell : Cell α) (state : Mach) : Fin (cell.size * cell.spec.elementSize) → BitVec 8 :=
  fun offset => state.mem (cell.dataAddress offset.val)
def headerOther (cell : Cell α) : BitVec 8 := BitVec.ofNat 8 (cell.spec.elementSize
    + if cell.linear then 128 else 0)
def MetadataRelated (cell : Cell α) (state : Mach) : Prop :=
  cell.size ≤ cell.spec.capacity ∧
  match cell.phase with
  | .raw | .initializing => True
  | .live _ | .persistent _ | .disposing _ =>
      readLE state.mem (cell.base + 8#64) 8 = BitVec.ofNat 64 cell.size ∧
      readLE state.mem (cell.base + 16#64) 8 = BitVec.ofNat 64 cell.spec.capacity
def PayloadRelated (cell : Cell α) (state : Mach) : Prop :=
  match cell.phase with
  | .raw | .initializing => True
  | .live value | .persistent value | .disposing value => cell.spec.payload cell.size
      (cell.dataBytes state) value
def ModeAllowed (cell : Cell α) (mode : RootMode) : Prop :=
  match cell.phase with
  | .raw | .initializing => mode = .storage
  | .live _ | .persistent _ => mode = .owned ∨ mode = .borrowed
  | .disposing _ => mode = .disposal

/-- Complete ownership ledger for a heap containing scalar arrays only.
There are no managed element edges; mixed constructor/array incoming edges
need an explicit heterogeneous relation rather than a root-count shortcut. -/
def CountsRelated (cell : Cell α) (roots : List Root) (state : Mach) : Prop :=
  let rc := (Header.read cell.base state).rc
  match cell.phase with
  | .raw =>
      credits roots .storage cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .initializing =>
      rc = 1#32 ∧ credits roots .storage cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .disposal cell.id = 0
  | .live _ =>
      rc.toNat = credits roots .owned cell.id ∧ 0 < credits roots .owned cell.id ∧
      credits roots .owned cell.id < 2^31 ∧ credits roots .storage cell.id = 0
          ∧ credits roots .disposal cell.id = 0
  | .persistent _ => rc = 0#32 ∧ credits roots .storage cell.id = 0
      ∧ credits roots .disposal cell.id = 0
  | .disposing _ =>
      rc = 1#32 ∧ credits roots .disposal cell.id = 1 ∧ credits roots .owned cell.id = 0 ∧
      credits roots .borrowed cell.id = 0 ∧ credits roots .storage cell.id = 0

/-- mi_malloc bytes are uninitialized. lean_alloc_object clears m_cs_sz;
initialized sarrays retain0 there and use size/capacity at+8/+16. -/
def HeaderRelated (cell : Cell α) (state : Mach) : Prop :=
  match cell.phase with
  | .raw => True
  | _ => (Header.read cell.base state).size = 0#16 ∧
      (Header.read cell.base state).other = cell.headerOther ∧ (Header.read cell.base state).tag
          = 248#8

structure Related (cell : Cell α) (roots : List Root) (state : Mach) : Prop where
  wellFormed : cell.object.WellFormed
  nonScalar : cell.base.getLsbD 0 = false
  header : cell.HeaderRelated state
  metadata : cell.MetadataRelated state
  payload : cell.PayloadRelated state
  counts : cell.CountsRelated roots state

def Exclusive (cell : Cell α) (roots : List Root) : Prop :=
  (∃ value, cell.phase = .live value) ∧ credits roots .owned cell.id = 1
      ∧ credits roots .borrowed cell.id = 0


theorem data_fits (cell : Cell α) (size : cell.size ≤ cell.spec.capacity) (offset : Nat)
    (bound : offset < cell.size * cell.spec.elementSize) : prefixBytes
        + offset < cell.spec.request.layout.bytes := by
  have monotone : cell.size * cell.spec.elementSize ≤ cell.spec.elementSize * cell.spec.capacity
      := by
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right cell.spec.elementSize size
  rw [cell.spec.layout]
  unfold requestedBytes
  omega
theorem exclusive_rc_one (cell : Cell α) (roots : List Root) (state : Mach)
    (related : cell.Related roots state) (exclusive : cell.Exclusive roots) :
        (Header.read cell.base state).rc = 1#32 := by
  obtain ⟨⟨value, phase⟩, owned, borrowed⟩ := exclusive
  have count := related.counts
  simp only [CountsRelated, phase] at count
  apply BitVec.eq_of_toNat_eq
  exact count.1.trans owned

end Cell




/-- Allocation geometry only. The dummy tag0 scalar spec is never asserted
to satisfy scalar Cell.Related; the actual sarray relation below has tag248. -/
def Cell.footprint (cell : Cell α) : Rep.Cell Unit where
  id := cell.id
  page := cell.page
  base := cell.base
  spec := {
    request := cell.spec.request
    tag := 0#8
    ctorTag := by decide
    payload := fun _ _ => True
    functional := fun _ _ _ _ _ => Subsingleton.elim _ _}
  phase := .raw

structure Heap (α : Type u) where
  cells : List (Cell α)
  geometry : Rep.Heap Unit

def RootRelated (cells : List (Cell α)) (root : Root) (state : Mach) : Prop :=
  match root.value with
  | .scalar value => root.location.read state = Scalar.encode value ∧ (root.mode = .owned
      ∨ root.mode = .borrowed)
  | .object id => ∃ cell, cell ∈ cells ∧ cell.id = id ∧ root.location.read state = cell.base
      ∧ cell.ModeAllowed root.mode

namespace Heap

/-- Complete sequential scalar-array heap, with every root, allocator page,
private region and RC accounted for. This initial typed relation admits only
sarray cells, so no constructor incoming edges are silently omitted. -/
structure Related (heap : Heap α) (state : Mach) : Prop where
  footprintCells : heap.geometry.cells = heap.cells.map Cell.footprint
  footprint : heap.geometry.FootprintRelated state
  cells : ∀ cell, cell ∈ heap.cells → cell.Related heap.geometry.roots state
  roots : ∀ root, root ∈ heap.geometry.roots → RootRelated heap.cells root state
  unpagedPersistent : ∀ cell, cell ∈ heap.cells → cell.page = none → ∃ value, cell.phase
      = .persistent value

theorem metadata_read (heap : Heap α) (state : Mach) (related : heap.Related state)
    (cell : Cell α) (member : cell ∈ heap.cells) (value : α) (phase : cell.phase = .live value) :
    cell.size ≤ cell.spec.capacity ∧ readLE state.mem (cell.base + 8#64) 8
        = BitVec.ofNat 64 cell.size ∧
      readLE state.mem (cell.base + 16#64) 8 = BitVec.ofNat 64 cell.spec.capacity := by
  simpa only [Cell.MetadataRelated, phase] using (related.cells cell member).metadata

theorem data_permissions (heap : Heap α) (state : Mach) (related : heap.Related state)
    (cell : Cell α) (member : cell ∈ heap.cells) (offset : Nat)
        (bound : offset < cell.size * cell.spec.elementSize) :
    heap.geometry.permissions.readable (cell.dataAddress offset)
        ∧ heap.geometry.permissions.writable (cell.dataAddress offset) := by
  have fits := cell.data_fits (related.cells cell member).metadata.1 offset bound
  have usable := cell.spec.request.fits
  have shadow : cell.footprint ∈ heap.geometry.cells := by
    rw [related.footprintCells]
    exact List.mem_map.mpr ⟨cell, member, rfl⟩
  have hin : prefixBytes + offset < cell.spec.request.usableBytes := by omega
  exact ⟨related.footprint.cellReadable cell.footprint shadow _ hin,
    related.footprint.cellWritable cell.footprint shadow _ hin⟩

end Heap

end IsaWitness.Release.TwoRun.CalleeSummary.Rep.SArray
