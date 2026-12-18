/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
/-!
# `Release.TwoRun.CalleeSummary.DecRef.ExampleRel`: the instance meets the Spec's `Local` guard

`geom` is related to `M` (both cells, both roots, the page, the five private regions), and
`Spec.Entry` and `Spec.Local` hold at load base `B`'s map slot.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.DecRef (Entry Local)
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
set_option autoImplicit false

theorem pageRel : page.Related geom.cells geom.permissions M := by
  refine {
    metadataFits := by decide
    metadataBounds := by show PG.toNat + 32 ≤ 2 ^ 64; decide
    usableHeader := by decide
    alignmentPositive := by decide
    capacityBound := by decide
    uniqueBlocks := by decide
    partition := by decide
    activeHead := by decide +kernel
    localHead := by decide +kernel
    used := by decide +kernel
    capacity := by decide +kernel
    activeChain := trivial
    localChain := trivial
    geometry := ?_
    blocksApart := ?_
    allocatedClass := ?_
    metadataReadable := fun _ _ => trivial
    metadataWritable := fun _ _ => trivial
    blockReadable := fun _ _ _ _ => trivial
    blockWritable := fun _ _ _ _ => trivial }
  · intro base hb
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [Page.block, Region.WellFormed] <;> decide
  · intro a ha b hb hne
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [Page.block, Region.Disjoint]; decide)
  · intro cell hc _
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide

theorem targetRel : target.Related geom.roots M := by
  refine ⟨?_, by decide, by decide +kernel, by decide +kernel, ?_, trivial, ?_⟩
  · unfold LiveObject.WellFormed; decide
  · exact (by decide +kernel : (Header.read B2 M).tag = 0#8)
  · exact ⟨by decide +kernel, by decide, by decide, by decide, by decide⟩

theorem otherRel : other.Related geom.roots M := by
  refine ⟨?_, by decide, by decide +kernel, by decide +kernel, ?_, trivial, ?_⟩
  · unfold LiveObject.WellFormed; decide
  · exact (by decide +kernel : (Header.read B1 M).tag = 0#8)
  · exact ⟨by decide +kernel, by decide, by decide, by decide, by decide⟩

theorem rootsRel : ∀ r ∈ geom.roots, RootRelated geom.cells r M := by
  intro r hr
  simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨target, List.mem_cons_self, rfl, by decide +kernel, Or.inl rfl⟩
  · exact ⟨other, by simp [geom], rfl, by decide +kernel, Or.inl rfl⟩

theorem related : geom.Related M := by
  refine {
    cells := ?_, roots := rootsRel, pages := ?_, objectIds := by decide, objectBases := by decide,
    rootIds := by decide, rootLocations := by decide, pageIds := by decide,
    privateIds := by decide, objectFresh := ?_, rootFresh := ?_, pageFresh := ?_,
    privateFresh := ?_, rootAdmitted := ?_, rootSlot := ?_, rootSlotsApart := ?_,
    cellPages := ?_, unpagedPersistent := ?_,
    pageMetadata := ?_, privateBounds := ?_, privateApart := ?_,
    cellsApart := ?_, cellsPrivate := ?_, blocksPrivate := ?_, pagesApart := ?_,
    freeCells := ?_, cellReadable := fun _ _ _ _ => trivial,
    cellWritable := fun _ _ _ _ => trivial, privateReadable := fun _ _ _ _ => trivial,
    privateWritable := fun _ _ _ _ => trivial }
  · intro c hc
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact targetRel
    · exact otherRel
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; exact pageRel
  · intro c hc
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; decide
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · trivial
    · exact ⟨by decide, fun _ _ => trivial⟩
  · intro r hr a ha
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> cases ha
    exact ⟨stackR, by simp [geom], rfl, by unfold Region.Contains; decide⟩
  · intro u hu v hv hn a b ha hb
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> cases ha
    rcases hv with rfl | rfl <;> cases hb
    exact absurd rfl hn
  · intro c hc id hid
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases hid <;> exact ⟨page, List.mem_cons_self, rfl⟩
  · intro c hc h
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases h
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; exact ⟨metaR, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> unfold Region.WellFormed <;> decide
  · intro u hu v hv hn
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hn | (unfold Region.Disjoint; decide)
  · intro c hc d hd hn
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      first | exact absurd rfl hn | (unfold LiveObject.Disjoint; decide)
  · intro c hc r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc hr
    rcases hc with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      unfold Region.Disjoint <;> decide
  · intro p hp b hb r hr
    simp only [geom, List.mem_singleton] at hp
    subst hp
    simp only [geom, page, List.mem_cons, List.not_mem_nil, or_false] at hb hr
    rcases hb with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      unfold Region.Disjoint <;> decide
  · intro p hp q hq hn
    simp only [geom, List.mem_singleton] at hp hq
    subst hp hq; exact absurd rfl hn
  · intro p hp b hb
    simp only [geom, List.mem_singleton] at hp
    subst hp
    simp [page] at hb

theorem entry : Entry geom page [] target [other] () owner [otherRoot] M SP (B + mapSlot) := by
  refine ⟨related, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl,
    ⟨stackR, by simp [geom], rfl, by unfold Region.Contains; decide⟩, ?_, ?_,
    by decide +kernel, by decide,
    ⟨mapR, by simp [geom], rfl, by unfold Region.Contains; decide⟩,
    ⟨l1R, by simp [geom], rfl, by unfold Region.Contains; decide +kernel⟩,
    ⟨l2R, by simp [geom], rfl, by unfold Region.Contains; decide +kernel⟩⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨SLOT, rfl⟩
  · intro r hr a ha
    obtain rfl := List.mem_singleton.mp hr
    cases ha
    unfold Region.Disjoint; decide

theorem local_ : Local Unit geom page [] target [other] () owner [otherRoot] M SP (B + mapSlot)
    TLS :=
  ⟨entry, by decide +kernel, by decide⟩

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Example
