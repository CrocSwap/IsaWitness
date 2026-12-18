/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Reading
/-! Reading agreement across different interpretations of the same heap bytes. -/
@[expose] public section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export.CalleeSummary.Alloc Rep
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false
variable {α : Type} {heap : Heap α} {root : Root} {caller : List Root} {pg : Page}
  {rest : List Page} {spec : ScalarCtor α} {M : Mach} {sp tls : BitVec 64}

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

/-- The machine reading of any entry heap is fixed by its mirrored bytes, even for an
empty free list (the next pointer is needed only in the nonempty case). -/
theorem reading_agree (he : Entry heap root caller pg rest spec M sp tls)
    (m : ByteMap) (V : BitVec 64 → Option (BitVec 8)) {lb : BitVec 64}
    (agree : ∀ x, bytesOf' heap x → m x = M.mem x) :
    reading ⟨m, M.gpr⟩ sp tls V lb = reading M sp tls V lb := by
  obtain ⟨rel, -, -, pages, -, -, -, -, sel, -, thread, slot, -, -⟩ := he
  obtain ⟨r, hr, -, cr⟩ := thread
  obtain ⟨u, hu, -, cu⟩ := slot
  have pair : threadPair ⟨m, M.gpr⟩ tls = threadPair M tls :=
    read_inside (rel.privateBounds r hr) cr (fun x hx => agree x (.inr (.inr ⟨r, hr, hx⟩)))
  have addr : pageSlot ⟨m, M.gpr⟩ tls = pageSlot M tls := by
    unfold pageSlot heapBase
    rw [pair]
    rfl
  have p : page ⟨m, M.gpr⟩ tls = page M tls := by
    unfold page
    rw [addr]
    exact read_inside (rel.privateBounds u hu) cu
      (fun x hx => agree x (.inr (.inr ⟨u, hu, hx⟩)))
  have pm : pg ∈ heap.pages := by rw [pages]; exact List.mem_cons_self
  have old := rel.pages pg pm
  have metaEq : ∀ x, InRegion pg.metadata.base pg.metadata.bytes x → m x = M.mem x :=
    fun x hx => agree x (.inr (.inl ⟨pg, pm, .inl hx⟩))
  have fits := old.metadataFits
  have hd := read_inside old.metadataBounds
    (pg.metadata.slice_contains old.metadataBounds 8 8 (by decide)
      (by change 8 + 8 ≤ pg.metadataBytes; omega)) metaEq
  have used := read_inside old.metadataBounds
    (pg.metadata.slice_contains old.metadataBounds 16 4 (by decide)
      (by change 16 + 4 ≤ pg.metadataBytes; omega)) metaEq
  change readLE m (pg.base + 8#64) 8 = readLE M.mem (pg.base + 8#64) 8 at hd
  change readLE m (pg.base + 16#64) 4 = readLE M.mem (pg.base + 16#64) 4 at used
  simp only [reading, pair, p, sel, hd, used, old.activeHead]
  cases ha : pg.active with
  | nil => simp
  | cons b bs =>
    have bm : b ∈ pg.blocks := old.partition.mem_iff.mp (by simp [ha])
    have hb := (old.geometry b bm).2.2.2
    have next := read_inside (m := m) (n := M.mem) (a := b) (k := 8) hb
      ⟨Nat.le_refl _, Nat.add_le_add_left old.usableHeader _⟩
      (fun x hx => agree x (.inr (.inl ⟨pg, pm, .inr ⟨b, bm, hx⟩⟩)))
    simp [next]

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
