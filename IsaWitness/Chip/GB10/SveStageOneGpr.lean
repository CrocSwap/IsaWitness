/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOneCycle
public import IsaWitness.Chip.GB10.WhileloStageOneCycle
public import IsaWitness.Chip.GB10.Ld1bBiStageOneCycle
public import IsaWitness.Chip.GB10.St1bBiStageOneCycle
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- At the fourteen sites, only CNTB can change any GPR and only X6 is written. -/
theorem gb10_sve_stage_one_gpr {real : Type} [SailReal real]
    {base : Nat} {k : Key model} {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (h : (s.regs._PC.toNat - base,w,k) ∈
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
       (0xa1cac,0xe401e401#32,st1bBiKey)])
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    (∀ i : Fin 31, i.val ≠ 6 → final.regs.gpr[i.val] = s.regs.gpr[i.val]) ∧
    (k ≠ cntbKey → final.regs.gpr = s.regs.gpr) := by
  have unchanged (same : final.regs.gpr = s.regs.gpr) :
      (∀ i : Fin 31, i.val ≠ 6 → final.regs.gpr[i.val] = s.regs.gpr[i.val]) ∧
      (k ≠ cntbKey → final.regs.gpr = s.regs.gpr) :=
    ⟨fun _ _ => by rw [same],fun _ => same⟩
  by_cases key : k = cntbKey
  · have site : w = 0x0420e3e6#32 ∧
        (s.regs._PC.toNat - base = 0xa1b8c ∨ s.regs._PC.toNat - base = 0xa1c8c) := by
      subst k
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
        first | exact ⟨b,.inl a⟩ | exact ⟨b,.inr a⟩ | exfalso; revert c; decide +kernel
    rw [site.1] at view
    have g := (gb10_cntb_stage_one_cycle H matched aligned view site.2 ok user).2.1
    refine ⟨?_,fun ne => (ne key).elim⟩
    intro i ne
    rw [g]
    simp [Vector.getElem_setIfInBounds,ne,Ne.symm ne]
  apply unchanged
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩ | ⟨a,rfl,c⟩
  · exact (key c).elim
  · exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inl a,rfl,rfl,rfl⟩) ok user).2.1
  · exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inl a,rfl,rfl,rfl⟩) ok user).2.1
  · exact (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (key c).elim
  · exact (gb10_whilelo_stage_one_cycle (base := base) 31 0 H matched aligned view
      (.inl ⟨.inr a,rfl,rfl,rfl⟩) ok user).2.1
  · exact (gb10_whilelo_stage_one_cycle (base := base) 6 1 H matched aligned view
      (.inr ⟨.inr a,rfl,rfl,rfl⟩) ok user).2.1
  · exact (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_ld1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1
  · exact (gb10_st1bBi_stage_one_cycle (base := base) H matched aligned view
      (by rw [a]; simp) ok user).1

end IsaWitness.Chip.GB10
end
