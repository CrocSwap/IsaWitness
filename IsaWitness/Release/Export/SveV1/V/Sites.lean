/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.Libc
public import IsaWitness.Release.Export.SveV1.V.ByteSites

public section
namespace IsaWitness.Std.SveV1.Libc
set_option autoImplicit false
set_option maxRecDepth 16000

theorem siteCases {pc : Nat} {w : BitVec 32} {k : DeltaKey} (site : (pc, w, k) ∈ sites) :
    (k = .cntb ∧ (w.extractLsb' 0 5).toNat = 6) ∨
    (k = .whilelo ∧ ∃ (rn : BitVec 5) (pd : BitVec 4),
      w = Whilelo.encode ⟨0, 2, 1, rn, pd⟩ ∧
      (((pc = 0xa1b98 ∨ pc = 0xa1c98) ∧ w = 0x25221fe0#32 ∧ rn = 31 ∧ pd = 0) ∨
       ((pc = 0xa1b9c ∨ pc = 0xa1c9c) ∧ w = 0x25221cc1#32 ∧ rn = 6 ∧ pd = 1))) ∨
    (k = .ld1bBi ∧ ∃ a : Ld1bBi.Fields, w = Ld1bBi.encode a ∧ a.rn.toNat ≠ 31) ∨
    (k = .st1bBi ∧ ∃ a : St1bBi.Fields, w = St1bBi.encode a ∧
      a.rn.toNat ≠ 31 ∧ St1bBi.width a = 8) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at site
  rcases site with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, 31, 0, rfl, .inl ⟨.inl rfl, rfl, rfl, rfl⟩⟩)
  · exact .inr (.inl ⟨rfl, 6, 1, rfl, .inr ⟨.inl rfl, rfl, rfl, rfl⟩⟩)
  · exact .inr (.inr (.inl ⟨rfl, ⟨0, 0, 1, 0⟩, rfl, by decide⟩))
  · exact .inr (.inr (.inl ⟨rfl, ⟨1, 1, 1, 1⟩, rfl, by decide⟩))
  · exact .inr (.inr (.inr ⟨rfl, ⟨0, 0, 0, 0, 0⟩, rfl, by decide, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, ⟨0, 1, 1, 0, 1⟩, rfl, by decide, rfl⟩))
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, 31, 0, rfl, .inl ⟨.inr rfl, rfl, rfl, rfl⟩⟩)
  · exact .inr (.inl ⟨rfl, 6, 1, rfl, .inr ⟨.inr rfl, rfl, rfl, rfl⟩⟩)
  · exact .inr (.inr (.inl ⟨rfl, ⟨0, 0, 1, 0⟩, rfl, by decide⟩))
  · exact .inr (.inr (.inl ⟨rfl, ⟨1, 1, 1, 1⟩, rfl, by decide⟩))
  · exact .inr (.inr (.inr ⟨rfl, ⟨0, 0, 0, 0, 0⟩, rfl, by decide, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, ⟨0, 1, 1, 0, 1⟩, rfl, by decide, rfl⟩))

end IsaWitness.Std.SveV1.Libc
