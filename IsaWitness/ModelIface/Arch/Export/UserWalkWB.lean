/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.Arch.Interface.Translate.Equiv
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.UserTopAddr

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof (ldfAttrs classRel normalRel)
namespace IsaWitness.Std.Translate.Proof.User
set_option autoImplicit false

/-- Characterize Normal WB without equating the unassigned memory hints.
The tagged 0xf0 encoding is a separate case in the architectural decode. -/
private theorem normalWB_iff_mair {a : BitVec 8} {m : MemoryAttributes} (h : classRel a m) :
    (m.memtype = .MemType_Normal ∧ m.inner.attrs = MemAttr_WB ∧ m.outer.attrs =
        MemAttr_WB) ↔ a = 0xf0#8 ∨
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


private theorem attrWB {n : BitVec 4} (h : (n != 4#4 && n.getLsbD 2) = true) :
    ldfAttrs n = MemAttr_WB := by
  obtain ⟨ne, bit⟩ := Bool.and_eq_true_iff.mp h
  simp [ldfAttrs, bne_iff_ne.mp ne, bit]

public theorem walkAddressWB [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {u m : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {aligned : Bool} {size : Int} {ad : AddressDescriptor}
    (hu : InScope u va acc c) (hnf : (acc.acctype == AccessType.AccessType_IFETCH) = false)
    (hrun : AArch64_TranslateAddress va acc aligned size u = .ok ad m) (hf : IsFault ad = false)
    (wb : ∀ alt ∈ (translate c (memOf u) (accessOf acc aligned) va).alts,
      ∀ pa a ng gp, alt.outcome = .ok pa a ng gp →
      a.forceNC = false ∧ (a.mairByte = 0xf0#8 ∨
        ((a.mairByte.extractLsb' 4 4 != 4#4 && (a.mairByte.extractLsb' 4 4).getLsbD 2) = true ∧
         (a.mairByte.extractLsb' 0 4 != 4#4 && (a.mairByte.extractLsb' 0 4).getLsbD 2) = true))) :
    ∃ alt ∈ (translate c (memOf u) (accessOf acc aligned) va).alts,
      ∃ evs, m.events.toList = u.events.toList ++ evs ∧
      memAccesses evs = accessesOf (translate c (memOf u) (accessOf acc aligned) va) alt.update ∧
      (ad.memattrs.memtype = .MemType_Normal ∧ ad.memattrs.inner.attrs = MemAttr_WB ∧
        ad.memattrs.outer.attrs = MemAttr_WB) ∧
      ∃ a ng gp, alt.outcome = .ok ad.paddress.address.toNat a ng gp := by
  obtain ⟨ad', m', he, alt, halt, evs, hag, hclass, hframe, hlog, _⟩ :=
    translateAddress_with_classV2 hu hu.kind aligned size
  rw [hrun] at he
  cases he
  refine ⟨alt, halt, evs, ?_, hlog, ?_⟩
  · have eq := hframe.2.2.1
    unfold leafBase at eq
    split at eq
    · simpa only [regsAt, hnf, Bool.false_eq_true, ↓reduceIte] using eq
    · exact eq
  have ho := hag.2
  cases hx : alt.outcome with
  | fault k l =>
    rw [hx] at ho
    have hc : ad.fault.statuscode = k.code := ho.1
    unfold IsFault at hf
    rw [hc] at hf
    cases k <;> contradiction
  | ok pa a ng gp =>
    rw [hx] at ho hclass
    obtain ⟨hn, hw⟩ := wb alt halt pa a ng gp hx
    have heq : ad.paddress.address.toNat = pa := ho.2.1
    refine ⟨(normalWB_iff_mair (hclass hn)).mpr ?_, a, ng, gp, by rw [heq]⟩
    exact hw.imp_right fun h => ⟨attrWB h.1, attrWB h.2⟩

end IsaWitness.Std.Translate.Proof.User
