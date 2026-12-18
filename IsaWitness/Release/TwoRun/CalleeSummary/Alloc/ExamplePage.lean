/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Entry Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false

theorem pageRel : page.Related geom.cells geom.permissions M := by
  refine {
    metadataFits := by decide
    metadataBounds := by show PG.toNat + 32 ≤ 2 ^ 64; decide
    usableHeader := by decide
    alignmentPositive := by decide
    capacityBound := by decide
    uniqueBlocks := by decide
    partition := ?_
    activeHead := by decide +kernel
    localHead := by decide +kernel
    used := by decide +kernel
    capacity := by decide +kernel
    activeChain := ⟨by decide +kernel, trivial⟩
    localChain := trivial
    geometry := ?_
    blocksApart := ?_
    allocatedClass := ?_
    metadataReadable := fun _ _ => trivial
    metadataWritable := fun _ _ => trivial
    blockReadable := fun _ _ _ _ => trivial
    blockWritable := fun _ _ _ _ => trivial }
  · exact List.Perm.refl _
  · intro base hb
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only [Page.block, Region.WellFormed] <;> decide
  · intro a ha b hb hne
    simp only [page, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hne | (simp only [Page.block, Region.Disjoint]; decide)
  · intro cell hc _
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; decide

theorem liveRel : live.Related geom.roots M := by
  refine ⟨?_, by decide, by decide +kernel, by decide +kernel, ?_, trivial, ?_⟩
  · unfold LiveObject.WellFormed; decide
  · exact (by decide +kernel : (Header.read B2 M).tag = 0#8)
  · exact ⟨by decide +kernel, by decide, by decide, by decide, by decide⟩

theorem rootsRel : ∀ r ∈ geom.roots, RootRelated geom.cells r M := by
  intro r hr
  simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨live, List.mem_cons_self, rfl, rfl, Or.inl rfl⟩
  · exact ⟨live, List.mem_cons_self, rfl, by decide +kernel, Or.inr rfl⟩

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
