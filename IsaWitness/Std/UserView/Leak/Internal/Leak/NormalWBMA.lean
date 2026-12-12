module
public import IsaWitness.Std.Arch.Translate.Defs.L4.MA
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Read

/-! The assigned MAIR fields determine the two write-back attributes.
This is the raw decode. A caller must separately rule out the non-cacheable override. -/
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std.Translate.Proof (ldfAttrs classRel normalRel)
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- Characterize Normal WB without equating the unassigned memory hints.
The tagged 0xf0 encoding is a separate case in the architectural decode. -/
public theorem normalWB_iff_mair {a : BitVec 8} {m : MemoryAttributes} (h : classRel a m) :
    NormalWB m ↔ a = 0xf0#8 ∨
      (ldfAttrs (a.extractLsb' 4 4) = MemAttr_WB ∧ ldfAttrs (a.extractLsb' 0 4) = MemAttr_WB) := by
  unfold classRel at h
  split at h
  · rename_i hd
    have ne : a ≠ 0xf0#8 := by intro e; subst a; contradiction
    constructor
    · intro hw; have ht := hw.1; rw [h.1] at ht; contradiction
    · rintro (e | ⟨e, _⟩)
      · exact (ne e).elim
      · rw [hd] at e; contradiction
  unfold normalRel at h
  obtain ⟨ht, h⟩ := h
  split at h
  · rename_i he
    subst a
    refine iff_of_false (fun hw => ?_) (by decide)
    have e := hw.2.2
    rw [h.1] at e
    contradiction
  split at h
  · rename_i he
    subst a
    refine iff_of_false (fun hw => ?_) (by decide)
    have e := hw.2.2
    rw [h.1] at e
    contradiction
  split at h
  · rename_i he
    exact iff_of_true ⟨ht, h.2.1, h.1⟩ (.inl he)
  · rename_i ne
    exact ⟨fun hw => .inr ⟨h.1.1.symm.trans hw.2.2, h.2.1.1.symm.trans hw.2.1⟩,
      fun hw => ⟨ht, h.2.1.1.trans (hw.resolve_left ne).2, h.1.1.trans (hw.resolve_left ne).1⟩⟩

end IsaWitness.Std.Leak
