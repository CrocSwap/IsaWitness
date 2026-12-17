/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ExamplePage
@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
open IsaWitness.Release.TwoRun.CalleeSummary.Rep
open IsaWitness.Release.Export.CalleeSummary.Alloc (Entry Warm)
open IsaWitness.Release.Export.CalleeSummary.Push (bytesOf')
set_option autoImplicit false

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
    simp only [geom, List.mem_singleton] at hc
    subst hc; exact liveRel
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; exact pageRel
  · intro c hc
    simp only [geom, List.mem_singleton] at hc
    subst hc; decide
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; decide
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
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
    simp only [geom, List.mem_singleton] at hc
    subst hc; cases hid; exact ⟨page, List.mem_cons_self, rfl⟩
  · intro c hc h
    simp only [geom, List.mem_singleton] at hc
    subst hc; cases h
  · intro p hp
    simp only [geom, List.mem_singleton] at hp
    subst hp; exact ⟨metaR, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> unfold Region.WellFormed <;> decide
  · intro u hu v hv hn
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hn | (unfold Region.Disjoint; decide)
  · intro c hc d hd hn
    simp only [geom, List.mem_singleton] at hc hd
    subst hc hd; exact absurd rfl hn
  · intro c hc r hr
    simp only [geom, List.mem_singleton] at hc
    subst hc
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> unfold Region.Disjoint <;> decide
  · intro p hp b hb r hr
    simp only [geom, List.mem_singleton] at hp
    subst hp
    simp only [geom, page, List.mem_cons, List.not_mem_nil, or_false] at hb hr
    rcases hb with rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;>
      unfold Region.Disjoint <;> decide
  · intro p hp q hq hn
    simp only [geom, List.mem_singleton] at hp hq
    subst hp hq; exact absurd rfl hn
  · intro p hp b hb c hc
    simp only [geom, List.mem_singleton] at hp hc
    subst hp hc
    simp only [page, List.append_nil, List.mem_singleton] at hb
    subst hb; unfold Region.Disjoint; decide

theorem warm : Warm geom owner [aliasSlot] page [] spec M SP TLS := by
  refine ⟨⟨related, rfl, rfl, rfl, rfl, rfl, by decide, rfl, by decide +kernel,
    ⟨stackR, by simp [geom], rfl, by unfold Region.Contains; decide⟩,
    ⟨thread, by simp [geom], rfl, by unfold Region.Contains; decide⟩,
    ⟨cache, by simp [geom], rfl, by unfold Region.Contains; decide +kernel⟩,
    ?_, ?_⟩, B1, [], rfl⟩
  · intro r hr i hi
    obtain rfl := List.mem_singleton.mp hr
    cases hi
  · intro r hr a ha
    simp only [geom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> cases ha
    unfold Region.Disjoint; decide

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Example
