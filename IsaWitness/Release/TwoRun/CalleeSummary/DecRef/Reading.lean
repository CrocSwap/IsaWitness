/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Guards
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Trace
public import IsaWitness.Release.TwoRun.CalleeSummary.HeapAt
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Reading`: the trace data from the entry machine (D2309 C3)

`reading b M sp tls V`: the Local trace's entry data at load base `b`, every memory field read
through the Spec's own page lookup (`mapPointer`, `segmentPointer`, `selectedPage` at
`b + mapSlot`); `chosen b s` reads the entry state's EL0 view. `reading_agree`: any `Entry`
reading's byte map gives the same data (every read byte is a heap byte). `mAt`: the byte map
after the trace's seven stores, in program order. `ReleasedX`: `Spec.Released` over low heap
readings (as `Alloc.AllocatedX`; the trace invariant's view covers low addresses only).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.DecRef
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
set_option autoImplicit false

/-- The Local trace's entry data at load base `b` from the machine `M`. -/
def reading (b : BitVec 64) (M : Mach) (sp tls : BitVec 64) (V : BitVec 64 → Option (BitVec 8)) :
    Ent :=
  let ms := b + mapSlot
  let p := selectedPage M ms
  ⟨b, M.gpr, sp, readLE M.mem (object M) 4, readLE M.mem (object M + 4#64) 4, mapPointer M ms,
    segmentPointer M ms, p, readLE M.mem p 8, tls, readLE M.mem (p + 24#64) 8,
    readLE M.mem (p + 16#64) 4, V⟩

/-- The entry data of the state `s` (its EL0 view, unreadable bytes as `0`). -/
def chosen (b : BitVec 64) (s : State) : Ent :=
  reading b (machOf s (fun x => (el0ReadByte? s x).getD 0#8)) s.regs.SP_EL0
    (IsaWitness.Release.Export.CalleeSummary.Alloc.tpidr s) (el0ReadByte? s)

namespace Ent
variable (e : Ent)

/-- The byte map `m` after the prologue's four `stp`. -/
def mStack (m : ByteMap) : ByteMap :=
  writeLE (writeLE (writeLE (writeLE m (e.sp - 64#64) 16
    ((e.g0[30] ++ e.g0[29]).cast (by decide)))
    (e.sp - 48#64) 16 ((e.g0[23] ++ e.g0[24]).cast (by decide)))
    (e.sp - 32#64) 16 ((e.g0[21] ++ e.g0[22]).cast (by decide)))
    (e.sp - 16#64) 16 ((e.g0[19] ++ e.g0[20]).cast (by decide))

/-- The byte map `m` after all seven stores, in program order. -/
def mAt (m : ByteMap) : ByteMap :=
  writeLE (writeLE (writeLE (e.mStack m) (e.pg + 24#64) 8 e.a) e.a 8 e.head)
    (e.pg + 16#64) 4 (e.used - 1#32)

end Ent

/-- **The release post over low heap readings** (`Spec.Released` with `LowVAs`). -/
def ReleasedX (α : Type) (mapSlot : BitVec 64) (s t : State) : Prop :=
  ∀ (heap : Rep.Heap α) (pg : Page) (restPages : List Page) (target : Cell α)
    (restCells : List (Cell α)) (value : α) (owner : Root) (tail : List Root) (m : ByteMap),
    LowVAs (bytesOf' heap) → Mirrors s m (bytesOf' heap) →
    Entry heap pg restPages target restCells value owner tail (machOf s m) s.regs.SP_EL0 mapSlot →
    ∃ m' : ByteMap, Mirrors t m' (bytesOf' heap) ∧
      (freed heap pg restPages target restCells tail).Related (machOf t m')

private theorem read_inside {m n : ByteMap} {r : Region} {a : BitVec 64} {k : Nat}
    (hr : r.WellFormed) (hc : r.Contains ⟨a, k⟩)
    (eq : ∀ x, InRegion r.base r.bytes x → m x = n x) : readLE m a k = readLE n a k := by
  apply readLE_congr
  intro j hj
  apply eq
  unfold Region.WellFormed at hr
  simp only [Region.Contains] at hc
  unfold InRegion
  rw [toNat_add_ofNat (by omega)]
  omega

variable {α : Type} {heap : Rep.Heap α} {pg : Page} {rest : List Page} {target : Cell α}
  {restCells : List (Cell α)} {value : α} {owner : Root} {tail : List Root} {M : Mach}
  {sp tls : BitVec 64}

/-- **The entry data is fixed by the heap bytes** of any `Entry` reading. -/
theorem reading_agree (b : BitVec 64)
    (he : Entry heap pg rest target restCells value owner tail M sp (b + mapSlot))
    (m : ByteMap) (V : BitVec 64 → Option (BitVec 8))
    (agree : ∀ x, bytesOf' heap x → m x = M.mem x) :
    reading b ⟨m, M.gpr⟩ sp tls V = reading b M sp tls V := by
  have x0 := x0Base he
  have tm : target ∈ heap.cells := by rw [he.2.2.1]; exact List.mem_cons_self
  obtain ⟨rel, pages, -, -, -, -, -, -, -, -, -, -, -, -, sel, -, mapR, segR, pageR⟩ := he
  obtain ⟨r1, h1, -, c1⟩ := mapR
  obtain ⟨r2, h2, -, c2⟩ := segR
  obtain ⟨r3, h3, -, c3⟩ := pageR
  have pe : ∀ r, r ∈ heap.privateRegions → ∀ x, InRegion r.region.base r.region.bytes x →
      m x = M.mem x := fun r hr x hx => agree x (.inr (.inr ⟨r, hr, hx⟩))
  have e1 : mapPointer ⟨m, M.gpr⟩ (b + mapSlot) = mapPointer M (b + mapSlot) :=
    read_inside (rel.privateBounds r1 h1) c1 (pe r1 h1)
  have s1 : segmentSlot ⟨m, M.gpr⟩ (b + mapSlot) = segmentSlot M (b + mapSlot) := by
    unfold segmentSlot; rw [e1]; rfl
  have e2 : segmentPointer ⟨m, M.gpr⟩ (b + mapSlot) = segmentPointer M (b + mapSlot) := by
    unfold segmentPointer; rw [s1]; exact read_inside (rel.privateBounds r2 h2) c2 (pe r2 h2)
  have s2 : pageSlot ⟨m, M.gpr⟩ (b + mapSlot) = pageSlot M (b + mapSlot) := by
    unfold pageSlot; rw [e2]; rfl
  have e3 : selectedPage ⟨m, M.gpr⟩ (b + mapSlot) = selectedPage M (b + mapSlot) := by
    unfold selectedPage; rw [s2]; exact read_inside (rel.privateBounds r3 h3) c3 (pe r3 h3)
  have ob : object ⟨m, M.gpr⟩ = target.base := x0
  have ob' : object M = target.base := x0
  have cw := (rel.cells target tm).wellFormed
  have fits := target.spec.request.fits
  have hdr := target.spec.request.layout.headerFits
  have ce : ∀ x, InRegion (Heap.cellRegion target).base (Heap.cellRegion target).bytes x →
      m x = M.mem x := fun x hx => agree x (.inl ⟨target, tm, hx⟩)
  have rcE : readLE m target.base 4 = readLE M.mem target.base 4 :=
    read_inside (r := Heap.cellRegion target) cw.2.2
      (by unfold Region.Contains Heap.cellRegion; simp only; omega) ce
  have hiE : readLE m (target.base + 4#64) 4 = readLE M.mem (target.base + 4#64) 4 :=
    read_inside (r := Heap.cellRegion target) cw.2.2
      ((Heap.cellRegion target).slice_contains cw.2.2 4 4 (by decide)
        (show 4 + 4 ≤ target.spec.request.usableBytes by omega)) ce
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have mf := old.metadataFits
  have metaEq : ∀ x, InRegion pg.metadata.base pg.metadata.bytes x → m x = M.mem x :=
    fun x hx => agree x (.inr (.inl ⟨pg, pm, .inl hx⟩))
  have ownE : readLE m pg.base 8 = readLE M.mem pg.base 8 :=
    read_inside old.metadataBounds
      (by unfold Region.Contains Page.metadata; simp only; omega) metaEq
  have headE : readLE m (pg.base + 24#64) 8 = readLE M.mem (pg.base + 24#64) 8 :=
    read_inside old.metadataBounds
      (pg.metadata.slice_contains old.metadataBounds 24 8 (by decide)
        (show 24 + 8 ≤ pg.metadataBytes by omega)) metaEq
  have usedE : readLE m (pg.base + 16#64) 4 = readLE M.mem (pg.base + 16#64) 4 :=
    read_inside old.metadataBounds
      (pg.metadata.slice_contains old.metadataBounds 16 4 (by decide)
        (show 16 + 4 ≤ pg.metadataBytes by omega)) metaEq
  simp only [reading, e1, e2, e3, sel, ob, ob', rcE, hiE, ownE, headE, usedE]

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
