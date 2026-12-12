/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.SveLibc
set_option autoImplicit false
set_option maxRecDepth 12000

private theorem selected {p : Pattern model} {w : BitVec 32}
    (hp : p ∈ patterns) (ha : p.active w (-1)) :
    ∃ q : Query, q.word = w ∧ q.floor = -1 ∧ (decoder Empty).select q = some p.key ∧
      ∀ s, (∀ t ∈ patterns, t.active w (-1) → Ready t.descriptor s) →
      ∃ e, lookup inventory p.key = some e ∧ WordResult e w s := by
  let q : Query := ⟨w,-1,p,hp,ha⟩
  have sel : (decoder Empty).select q = some p.key := pattern_first masks_separated hp ha
  refine ⟨q,rfl,rfl,sel,?_⟩
  intro s ready
  obtain ⟨k,hk,e,hit,res,_⟩ := run_registered q ready
  have eq := Option.some.inj (hk.symm.trans sel)
  subst k
  exact ⟨e,hit,res⟩

/-- D360 libc CFG inventory, restricted to the new SVE masks. The word is
given by the inventory. Fetch and readiness are separate obligations. -/
public theorem selected_at {pc : Nat} {w : BitVec 32} {k : Key model}
    (h : (pc,w,k) ∈
      [(0xa1b8c,0x0420e3e6#32,cntbKey),
       (0xa1b98,0x25221fe0#32,whileloKey),
       (0xa1b9c,0x25221cc1#32,whileloKey),
       (0xa1ba0,0xa400a020#32,ld1bBiKey),
       (0xa1ba4,0xa401a421#32,ld1bBiKey),
       (0xa1ba8,0xe400e000#32,st1bBiKey),
       (0xa1bac,0xe401e401#32,st1bBiKey),
       (0xa1c8c,0x0420e3e6#32,cntbKey),
       (0xa1c98,0x25221fe0#32,whileloKey),
       (0xa1c9c,0x25221cc1#32,whileloKey),
       (0xa1ca0,0xa400a020#32,ld1bBiKey),
       (0xa1ca4,0xa401a421#32,ld1bBiKey),
       (0xa1ca8,0xe400e000#32,st1bBiKey),
       (0xa1cac,0xe401e401#32,st1bBiKey)]) :
    ∃ q : Query, q.word = w ∧ q.floor = -1 ∧ (decoder Empty).select q = some k ∧
      ∀ s, (∀ t ∈ patterns, t.active w (-1) → Ready t.descriptor s) →
      ∃ e, lookup inventory k = some e ∧ WordResult e w s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  all_goals first
    | exact selected (p := ⟨cntbKey,cntb⟩) (by simp [patterns])
        ⟨of_decide_eq_true rfl,by decide +kernel⟩
    | exact selected (p := ⟨whileloKey,whilelo⟩) (by simp [patterns])
        ⟨of_decide_eq_true rfl,by decide +kernel⟩
    | exact selected (p := ⟨ld1bBiKey,ld1bBi⟩) (by simp [patterns])
        ⟨of_decide_eq_true rfl,by decide +kernel⟩
    | exact selected (p := ⟨st1bBiKey,st1bBi⟩) (by simp [patterns])
        ⟨of_decide_eq_true rfl,by decide +kernel⟩

end IsaWitness.Chip.GB10.SveLibc
